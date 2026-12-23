import Transition.PaperProof
import Transition.Clock

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
open scoped Topology
noncomputable section
set_option maxHeartbeats 350000

-- Monotonicity on the original graph space, with one eventual size cut-off.
theorem graph_event_eventual_mono {d : ℕ} {P Q : ∀ n, Graph n → Prop}
    (hP : Native11.graphEvent d P)
    (hPQ : ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, d < n → P n G → Q n G) :
    Native11.graphEvent d Q := by
  unfold Native11.graphEvent at hP ⊢
  intro ε hε
  obtain ⟨M,hM⟩ := hP ε hε
  obtain ⟨M',hM'⟩ := eventually_atTop.1 hPQ
  refine ⟨max M M', fun n hn he hdn => ?_⟩
  have hp := hM n (le_trans (le_max_left M M') hn) he hdn
  have hq := hM' n (le_trans (le_max_right M M') hn)
  exact ⟨hp.1,hp.2.trans (prob_mono (d:=d) (A:=P n) (B:=Q n) (fun G hg => hq G hdn hg))⟩


end
end HC_RRG
#print axioms HC_RRG.graph_event_eventual_mono
