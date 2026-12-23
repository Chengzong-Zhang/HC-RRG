"""Strict local verification of the portable HC-RRG checkpoint. No upload.
Run on a fresh extracted directory; defaults to two separate project builds.
"""
from pathlib import Path
import csv, datetime, hashlib, json, os, re, shutil, subprocess, sys, zipfile
R=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def req(x,msg):
    if not x:raise RuntimeError(msg)
def run(cmd,cwd,log,env):
    with log.open('w',encoding='utf8') as f:
        p=subprocess.run(cmd,cwd=cwd,stdout=f,stderr=subprocess.STDOUT,env=env)
    req(p.returncode==0,f'{cmd} exit={p.returncode}; {log}')
def check_sources(root):
    for l in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,n=l.split('  ',1);req(digest(root/n)==h,n)
def verify(root,runid):
    check_sources(root)
    req(not (root/'.lake/build').exists(),'project build tree must be fresh')
    env=os.environ.copy();env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None);env['P8_RUN_ID']=runid
    env.setdefault('LEAN_NUM_THREADS','4')
    run(['lean','--version'],root,root/'lean-version.log',env)
    req('version 4.19.0' in (root/'lean-version.log').read_text(),'Lean version')
    lock=json.loads((root/'toolchain.json').read_text())['packages']
    seed=env.get('HC_RRG_DEPENDENCY_SEED')
    if seed:
        # Only third-party dependencies may be seeded; project builds stay empty.
        # Seed is a caller-supplied external cache, never a Lake path dependency.
        dest=root/'.lake/packages';dest.mkdir(parents=True)
        for name in lock:
            shutil.copytree(Path(seed).resolve()/name,dest/name)
    elif env.get('HC_RRG_SKIP_CACHE')!='1':
        run(['lake','exe','cache','get'],root,root/'cache.log',env)
    else:
        run(['lake','update'],root,root/'dependency.log',env)
    for n,rev in lock.items():
        p=root/'.lake/packages'/n
        req(subprocess.check_output(['git','rev-parse','HEAD'],cwd=p,text=True).strip()==rev,n)
        req(not subprocess.check_output(['git','status','--porcelain','-uno'],cwd=p,text=True).strip(),n+' tracked changes')
    run(['lake','build',*(root/'build-targets.txt').read_text(encoding='utf8').splitlines()],root,root/'build.log',env)
    mods=(root/'modules.txt').read_text(encoding='utf8').splitlines()
    art={}
    for m in mods:
        for ext in ('.olean','.ilean'):
            p=root/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix(ext)
            req(p.is_file(),str(p));art[m+ext]=digest(p)
    run(['lake','env','lean','--run','audit/Replay.lean'],root,root/'replay.log',env)
    log=(root/'replay.log').read_text(encoding='utf8')
    req(log.splitlines()[0]=='RUN '+runid and log.splitlines()[-1]=='REPLAY_COMPLETE '+runid,'incomplete replay')
    for line in (root/'roots.tsv').read_text(encoding='utf8').splitlines():
        theorem,target=line.split('\t')
        req(f'{theorem} : {target} total=' in log,theorem)
    safe=set((root/'module-decls.tsv').read_text(encoding='utf8').splitlines())
    for line in (root/'excluded.tsv').read_text(encoding='utf8').splitlines():
        mod,k,u,p,a=line.split('\t')
        eager=re.fullmatch(r'(.+)\._elambda_\d+',k)
        eager_decl=eager is not None and a=='axiomInfo=true' and f'{mod}\t{eager[1]}' in safe
        rec=re.fullmatch(r'(.+)\._unsafe_rec',k)
        rec_decl=rec is not None and f'{mod}\t{rec[1]}' in safe
        req(mod in mods and ((u=='unsafe=true' and p=='partial=false' and
            (('_spec_' in k and '._at.' in k) or ('._cstage' in k and a=='axiomInfo=false') or eager_decl)) or
            (rec_decl and u=='unsafe=false' and p=='partial=true' and a=='axiomInfo=false')),line)
    req((root/'imports.txt').read_text(encoding='utf8').splitlines()==mods,'module mismatch')
    for k,h in art.items():
        m,e=k.rsplit('.',1);req(digest(root/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.'+e))==h,k)
    check_sources(root)
    return art
def main():
    if len(sys.argv)!=3:raise SystemExit('Usage: python verify.py /path/to/checkpoint.zip /path/to/new-verification-directory')
    stage=Path(sys.argv[2]).resolve();stage.mkdir()
    z=Path(sys.argv[1]).resolve()
    source=stage/'source';unpacked=stage/'unpacked'
    source.mkdir();unpacked.mkdir()
    for l in (R/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        _,n=l.split('  ',1);p=source/n;p.parent.mkdir(exist_ok=True,parents=True);shutil.copy2(R/n,p)
    shutil.copy2(R/'SHA256SUMS',source/'SHA256SUMS')
    with zipfile.ZipFile(z) as f:
        for item in f.infolist():
            req((unpacked/item.filename).resolve().is_relative_to(unpacked),'unsafe archive path')
        f.extractall(unpacked)
    a=verify(source,'source');b=verify(unpacked,'unpacked')
    req(a==b,'different build products')
    (stage/'comparison.json').write_text(json.dumps({'source_exit':0,'unpacked_exit':0,'artifact_count':len(a),'identical':True,'zip_sha256':digest(z),'paper_complete':False},indent=2))
if __name__=='__main__':main()
