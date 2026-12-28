import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.FullReplayJets
/-! # The uniform first derivative on an ordinary regular chart

Calculated positive fields have uniformly bounded first jets on
ordinary segments between nearby tracked points at identical free
inputs. In particular a field on the regular derivative chart is
Lipschitz there, with the same bound on all actual ordinary tests.
Source: `05-elimination.tex:120–135,439–493,891–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The derivative bound of a stored scalar is independent of the
particular nearby fixed-free tracking sequence used to read it. -/
theorem slot_lipschitz_on_tracking (W : Endpoint source) (i : Fin (W.d+1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℕ → Space (W.n+W.k)} {s : ℕ → ℕ},
      Tracks W.anchors.point W.b x s → (∀ᶠ a in atTop, x a ∈ W.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) → Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      ∀ᶠ a in atTop, |(W.slots i).value (y a) - (W.slots i).value (x a)| ≤ K * dist (y a) (x a) := by
  obtain ⟨rad,K,hrad,hK,jets⟩ := W.history.words_near (.base i) rfl (W.history.positive i) 1 1
  let K' := (((W.n+W.k : ℕ) : ℝ)+1)*K
  refine ⟨K',by positivity,?_⟩
  intro x y s tr inside fixed near
  have geometry := tr.segment_near inside fixed near hrad
  filter_upwards [geometry,tr.1.eventually jets] with a hg hj
  have analytic (z : Space (W.n+W.k)) (hz : z ∈ segment ℝ (x a) (y a)) : AnalyticAt ℝ (W.slots i).value z :=
    (W.slots i).analytic _ (by rw [W.history.slot_domain]; exact (hg z hz).1)
  have derivative (z : Space (W.n+W.k)) (hz : z ∈ segment ℝ (x a) (y a)) : ‖fderiv ℝ (W.slots i).value z‖ ≤ K' := by
    have read := hg z hz
    have hz' : z ∈ (W.slots i).core.realDomain := by rw [W.history.slot_domain]; exact read.1
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_le_words (analytic z hz) 1 K hK.le ?_).trans ?_
    · intro w hw
      exact hj z hz' read.2.1 read.2.2 w hw.le
    · rw [pow_one]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hK.le
  have result := (convex_segment (x a) (y a)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (analytic z hz).differentiableAt) derivative (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simpa only [Real.norm_eq_abs,dist_eq_norm] using result

#print axioms slot_lipschitz_on_tracking

end Hilbert16.CleanRoom.Endpoint
