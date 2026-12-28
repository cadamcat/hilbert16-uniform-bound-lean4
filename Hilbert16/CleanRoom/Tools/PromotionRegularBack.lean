import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionRegularAxis
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The back reading of the regular derivative replacement

The retained lower arguments and the next-to-top directional
derivative recover the independent ordinary coordinates of
regular chart. Positivity supplies a common derivative bound
at every tracked input of the normalized chart.
Source: `05-elimination.tex:184–201,710–748,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y W : Endpoint source} {r l a : ℕ} {z : Fin Y.n}

/-- Read the regular chart's ordinary inputs from the original
normalized directional input. -/
def regularBack (Y : Endpoint source) (dim : Y.n = a+1) (z : Fin Y.n) (r : ℕ)
    (x : Space (Y.n+Y.k)) : Space (a+1) :=
  Fin.snoc (fun j => x (Fin.castAdd Y.k (Fin.cast dim.symm j.castSucc)))
    (ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value x)

/-- The back reading is an identity on the actual regular chart. -/
theorem regularBack_input (b : Space a) (guess : Space 1)
    (dimY : Y.n = a+1) (last : z.val+1 = Y.n) (dimW : W.n = a+1) (start : Y.Earlier W)
    (steps : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)))
    (x : Space (W.n+W.k)) (hx : x ∈ W.field.core.realDomain) :
    regularBack Y dimY z r (Y.inputAt W start x) = W.field.ordinaryInput x ∘ Fin.cast dimW.symm := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [regularBack,Fin.snoc_last,regular_axis_coordinate b guess dimY last dimW start steps x hx]
    rfl
  · rw [regularBack,Fin.snoc_castSucc]
    have valid : j.val < Y.n := by have := j.isLt; omega
    obtain ⟨_,read⟩ := regular_axis_retained_place b guess dimY last dimW start steps
      (.ordinary j.val) j.isLt valid
    have read' := read x
    have wvalid : j.val < W.n := by have := j.isLt; omega
    simp only [InputPlace.read,dite_eq_left valid,dite_eq_left wvalid] at read'
    exact read'

set_option maxHeartbeats 2600000 in
/-- The derivative bound of the back reading is independent of the
tracked sequence of normalized inputs. -/
theorem regularBack_bound (Y : Endpoint source) (dim : Y.n = a+1) (z : Fin Y.n) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {x : ℕ → Space (Y.n+Y.k)} {s : ℕ → ℕ},
      Tracks Y.anchors.point Y.b x s → (∀ᶠ i in atTop, x i ∈ Y.field.core.realDomain) →
      ∀ᶠ i in atTop, DifferentiableAt ℝ (regularBack Y dim z r) (x i) ∧
        ‖fderiv ℝ (regularBack Y dim z r) (x i)‖ ≤ B := by
  obtain ⟨rad,K,hrad,hK,jets⟩ := Y.history.words_near (.base (Fin.last Y.d)) rfl (Y.history.positive _) (r+1) 1
  let B := ((Y.n+Y.k : ℕ) : ℝ) * K
  refine ⟨1+B,by positivity,?_⟩
  intro x s tr inside
  have ord := Metric.tendsto_nhds.mp tr.2.1 rad hrad
  filter_upwards [inside,tr.1.eventually jets,ord,tr.2.2 1 one_pos] with i hi hj ho hf
  let f := ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
  have dom : x i ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by rw [Y.history.slot_domain]; exact hi
  have analytic := analyticAt_ambientJet ((Y.slots (Fin.last Y.d)).analytic _ dom) (List.replicate (r-1) (Fin.castAdd Y.k z))
  have normF : ‖fderiv ℝ f (x i)‖ ≤ B := by
    change ‖fderiv ℝ f (x i)‖ ≤ _
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_le_words analytic 1 K hK.le ?_).trans ?_
    · intro v hv
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hv
      change |ambientJet (j :: List.replicate (r-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value (x i)| ≤ K
      apply hj _ dom
      · intro j
        exact (dist_le_pi_dist _ _ j).trans_lt ho
      · exact fun j => (hf j).le
      · simp
    · rw [pow_one]
  let D : Space (Y.n+Y.k) →L[ℝ] Space (a+1) := ContinuousLinearMap.pi (fun j => Fin.lastCases
    (fderiv ℝ f (x i)) (fun l => ContinuousLinearMap.proj (Fin.castAdd Y.k (Fin.cast dim.symm l.castSucc))) j)
  have has : HasFDerivAt (regularBack Y dim z r) D (x i) := by
    apply hasFDerivAt_pi.mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [regularBack,Fin.snoc_last,D,Fin.lastCases_last,ContinuousLinearMap.proj_pi] using analytic.differentiableAt.hasFDerivAt
    · simpa only [regularBack,Fin.snoc_castSucc,D,Fin.lastCases_castSucc,ContinuousLinearMap.proj_pi] using
        hasFDerivAt_apply (𝕜 := ℝ) (Fin.castAdd Y.k (Fin.cast dim.symm j.castSucc)) (x i)
  refine ⟨has.differentiableAt,?_⟩
  rw [has.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [D,ContinuousLinearMap.pi_apply,Fin.lastCases_last]
    exact ((fderiv ℝ f (x i)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (normF.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))
  · simp only [D,ContinuousLinearMap.pi_apply,Fin.lastCases_castSucc,ContinuousLinearMap.proj_apply]
    refine (norm_le_pi_norm _ _).trans ?_
    calc
      ‖v‖ = 1 * ‖v‖ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)

#print axioms regularBack_input
#print axioms regularBack_bound

end Hilbert16.CleanRoom.InductionCases
