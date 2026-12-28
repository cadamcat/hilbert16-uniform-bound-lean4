import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterBounds
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.VisibleExit
/-! # The transverse ratio and Taylor coefficients of a visible center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Z I E : Endpoint source}

/-- Visibility of the computed center relative to any positive floor
bounds its own monomial root below by a power of that floor, on the
actual composite clock. -/
theorem centerScale_floor_lower (j : Fin (Z.d+1)) (l : ℕ) (hl : 0 < l)
    (θ : NumericalWidth) (visible : Visible θ (Z.samples j)) (C : Segment Z I E) (r : ℕ)
    (L : Layout C 0 r) (ok : L.Regular) (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop,
      θ.value (C.index a) ^ K ≤ centerScale E (C.outputSlot j ok.1.slots) nz l a := by
  obtain ⟨K,hK,lower⟩ := centerScale_power_lower j l hl θ.value θ
    (fun a => (abs_of_pos (θ.positive a)).symm) visible C r L ok unit nz
  exact ⟨K,hK,lower.mono fun a h => by rwa [abs_of_pos (θ.positive _)] at h⟩

/-- The frequently bounded ratio has a real limiting value on a
further subsequence, with both entries read on the same realization. -/
theorem boundedRatio.select_limit (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (h : boundedRatio Z j l w) :
    Reached source fun I => Reached source fun E =>
      ∃ (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
        (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero),
        E.UnitAt (C.outputSlot j ok.1.slots) ∧
        (∀ order : ℕ, ∃ D : PrefixData I,
          L.Controlled D (fun a => min 1 |Z.samples j (C.clock a)|) order none) ∧
        ∃ (t : ℕ → ℕ) (u : ℝ), StrictMono t ∧
          Tendsto (fun a => w (C.index (t a)) /
            centerScale E (C.outputSlot j ok.1.slots) nz l (t a)) atTop (𝓝 u) := by
  obtain ⟨TagI,mI,kI,nI,dI,FI,bI,YI,BI,HI,
    TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,C,r,L,ok,unit,control,nz,K,hK,often⟩ := h
  let σ := centerScale HE.endpoint (C.outputSlot j ok.1.slots) nz l
  obtain ⟨s,hs,small⟩ := extraction_of_frequently_atTop often
  let ratio (a : ℕ) := w (C.index (s a)) / σ (s a)
  have inside (a : ℕ) : ratio a ∈ closedBall (0 : ℝ) K := by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    change |w (C.index (s a)) / σ (s a)| ≤ K
    rw [abs_div,abs_of_pos (centerScale_pos _ _ nz l _)]
    exact (div_le_iff₀ (centerScale_pos _ _ nz l _)).mpr (small a)
  obtain ⟨u,_,t,ht,lim⟩ := (isCompact_closedBall (0 : ℝ) K).tendsto_subseq inside
  apply HI.endpoint.reached
  apply HE.endpoint.reached
  exact ⟨C,r,L,ok,nz,unit,control,s ∘ t,u,hs.comp ht,lim⟩

/-- If the sum of the even normalized coefficient powers is bounded,
the entire finite coefficient vector has convergent readings on a
single further subsequence. -/
theorem normalized_coefficients_select {p l : ℕ} (hl : 0 < l)
    (multiple : ∀ i : Fin (p-1), (p-i.val) ∣ l)
    (v : ℕ → Space (p-1)) {B : ℝ}
    (bound : ∀ᶠ a in atTop, ∑ i : Fin (p-1), v a i ^ (2*(l/(p-i.val))) ≤ B) :
    ∃ (s : ℕ → ℕ) (γ : Space (p-1)), StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 γ) := by
  obtain ⟨N,tail⟩ := eventually_atTop.mp bound
  let t (a : ℕ) := a+N
  have ht : StrictMono t := fun _ _ hab => Nat.add_lt_add_right hab _
  have compact (a : ℕ) : v (t a) ∈ closedBall 0 (max B 1) := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_right B 1))]
    intro i
    rw [Real.norm_eq_abs]
    have powPos : 0 < l / (p-i.val) :=
      Nat.div_pos (Nat.le_of_dvd hl (multiple i)) (by have := i.isLt; omega)
    have term : v (t a) i ^ (2*(l/(p-i.val))) ≤ B :=
      (Finset.single_le_sum (f := fun i : Fin (p-1) => v (t a) i ^ (2*(l/(p-i.val))))
        (fun i _ => (even_two_mul _).pow_nonneg _) (Finset.mem_univ i)).trans
        (tail _ (Nat.le_add_left _ _))
    by_cases small : |v (t a) i| ≤ 1
    · exact small.trans (le_max_right _ _)
    · have h := le_self_pow₀ (le_of_not_ge small) (by omega : 2*(l/(p-i.val)) ≠ 0)
      rw [pow_mul,sq_abs,← pow_mul] at h
      exact h.trans (term.trans (le_max_left _ _))
  obtain ⟨γ,_,s,hs,lim⟩ := (isCompact_closedBall (0 : Space (p-1)) (max B 1)).tendsto_subseq compact
  exact ⟨t ∘ s,γ,ht.comp hs,lim⟩

#print axioms centerScale_floor_lower
#print axioms boundedRatio.select_limit
#print axioms normalized_coefficients_select

end Hilbert16.CleanRoom.InductionCases
