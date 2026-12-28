import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedWidth
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionSignedOriginal
import Hilbert16.CleanRoom.Tools.RecursionCenter
/-! # The original field as the controlling scale after promotion

The calibrated physical transverse value is bounded by the selected
positive reference width. The original signed Taylor limit then bounds
the distinguished scalar by a fixed power of that selected width.
Source: `05-elimination.tex:836–869,984–1026`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- The selected center-reference width pays the square of the actual
calibrated physical coordinate at that same selected hit. -/
theorem physical_width_cost (calculus : Packages.FormulaPacketClosure source)
    {d l : ℕ} {a : Space l} {q : Promotion l I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d a q ξ) (cal : R.Calibrated) :
    ∀ᶠ i in atTop, |R.physicalWidth (R.referenceIndex i)|^2 ≤ R.referenceTransverse i := by
  have compare := R.promotion_scale_bound calculus mode cal
  have pos := (R.hitScale_limits calculus).1
  obtain ⟨units,lim⟩ := R.reference_scale calculus
  rw [Calibrated,mode] at cal
  have lt : |lateralSign q.sign| < 2 := by cases q.sign <;> norm_num [lateralSign]
  filter_upwards [compare,pos,units,lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/16)),
    cal.abs.eventually (gt_mem_nhds lt)] with i hc hp hu hs hr
  rw [abs_div,abs_of_pos hp] at hr
  have width : |R.physicalWidth (R.referenceIndex i)| ≤ 2 * R.hitScale i := ((div_lt_iff₀ hp).mp hr).le
  have upper : |R.physicalWidth (R.referenceIndex i)| ≤ 4 * R.referenceTransverse i := by linarith
  calc |R.physicalWidth (R.referenceIndex i)|^2 ≤ (4 * R.referenceTransverse i)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) upper 2
    _ = (16 * R.referenceTransverse i) * R.referenceTransverse i := by ring
    _ ≤ R.referenceTransverse i := by nlinarith [mul_le_mul_of_nonneg_right hs.le hu.1.le]

#print axioms physical_width_cost

end LiftRequest

namespace InductionCases

/-- The original samples at a selected exact physical hit can be used
as the controlling width. The fixed lower comparison for the selected
physical transverse coordinate suffices, with no bound on the leading
monomial from below. -/
theorem original_sample_scale_of_axis_limit (i : Fin (X.d+1)) (p : ℕ) (hp : 0 < p)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (selected : ℕ → ℕ) (strict : StrictMono selected) (w : ℕ → ℝ)
    (small : Tendsto w atTop (𝓝 0))
    {c : ℝ} (hc : c ≠ 0)
    (lim : Tendsto (fun a => (X.samples i (selected a) / X.leadingSize i nz (selected a)) / w a^p) atTop (𝓝 c))
    (ρ : ℕ → ℝ) (N : ℕ) (power : ∀ᶠ a in atTop, |w a|^N ≤ ρ a) :
    Tendsto (fun a => min 1 |X.samples i (selected a)|) atTop (𝓝 0) ∧
      (∀ᶠ a in atTop, 0 < min 1 |X.samples i (selected a)| ∧ min 1 |X.samples i (selected a)| ≤ 1) ∧
      ∀ᶠ a in atTop, (min 1 |X.samples i (selected a)|)^(N+1) ≤ ρ a := by
  let f := X.samples i ∘ selected
  let σ := fun a => |w a|
  let K := |c|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have σpos : ∀ᶠ a in atTop, 0 < σ a := by
    filter_upwards [lim.eventually_ne hc] with a ha
    apply abs_pos.mpr
    intro zero
    exact ha (by rw [zero,zero_pow hp.ne',div_zero])
  have σlim : Tendsto σ atTop (𝓝 0) := by simpa only [abs_zero] using small.abs
  have upper : ∀ᶠ a in atTop, |f a| ≤ K * σ a := by
    have hl := strict.tendsto_atTop.eventually (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz))
    filter_upwards [hl,lim.abs.eventually
      (gt_mem_nhds (lt_add_one |c|)),σlim.eventually (gt_mem_nhds one_pos),σpos] with a hlead hratio hσ hpos
    have leadPos : 0 < X.leadingSize i nz (selected a) := Real.exp_pos _
    change |(X.samples i (selected a) / X.leadingSize i nz (selected a)) / w a^p| < K at hratio
    rw [abs_div,abs_div,abs_pow,abs_of_pos leadPos] at hratio
    change |f a| / X.leadingSize i nz (selected a) / σ a^p < K at hratio
    have bound := (div_lt_iff₀ leadPos).mp ((div_lt_iff₀ (pow_pos hpos _)).mp hratio)
    calc |f a| ≤ (K * σ a^p) * X.leadingSize i nz (selected a) := bound.le
      _ ≤ K * σ a^p := mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans hlead)
      _ ≤ K * σ a := mul_le_mul_of_nonneg_left (by
        simpa only [pow_one] using pow_le_pow_of_le_one hpos.le hσ.le hp) hK.le
  have vanish : Tendsto f atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using σlim.const_mul K)
    simpa only [Real.norm_eq_abs] using upper
  have nonzero : ∀ᶠ a in atTop, f a ≠ 0 := by
    filter_upwards [lim.eventually_ne hc] with a ha
    intro zero
    apply ha
    change (X.samples i (selected a) / X.leadingSize i nz (selected a)) / w a^p = 0
    rw [show X.samples i (selected a) = 0 from zero,zero_div,zero_div]
  have absLim := vanish.abs
  rw [abs_zero] at absLim
  have ηlim : Tendsto (fun a => min 1 |X.samples i (selected a)|) atTop (𝓝 0) := by
    change Tendsto (fun a => min 1 |f a|) atTop (𝓝 0)
    simpa only [min_eq_right zero_le_one] using (tendsto_const_nhds (x := (1 : ℝ))).min absLim
  refine ⟨ηlim,nonzero.mono fun a ha => ⟨lt_min one_pos (abs_pos.mpr ha),min_le_left _ _⟩,?_⟩
  have tiny : Tendsto (fun a => |f a| * K^N) atTop (𝓝 0) := by simpa only [zero_mul] using absLim.mul_const (K^N)
  filter_upwards [upper,power,tiny.eventually (gt_mem_nhds one_pos),σpos] with a hu hw ht hpos
  change (min 1 |f a|)^(N+1) ≤ ρ a
  calc (min 1 |f a|)^(N+1) ≤ |f a|^(N+1) := pow_le_pow_left₀ (le_min zero_le_one (abs_nonneg _)) (min_le_right _ _) _
    _ ≤ |f a| * (K * σ a)^N := by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
    _ = (|f a| * K^N) * σ a^N := by rw [mul_pow,mul_assoc]
    _ ≤ σ a^N := mul_le_of_le_one_left (pow_nonneg hpos.le _) ht.le
    _ ≤ ρ a := hw

#print axioms original_sample_scale_of_axis_limit

namespace PromotionCall

variable {origin : RootCertificate P A} (Q : PromotionCall origin)

theorem original_field_cost (negligible : FloorNegligible Q.θ (Q.Z.samples Q.j)) {I E : Endpoint origin.prepared} (V : Segment Q.X I E) (hits : V.Hits)
    (s : ℕ → ℕ) (hs : StrictMono s) (clock : ∀ a, V.index a = Q.clock (s a))
    (ρ : ℕ → ℝ) (N : ℕ)
    (power : ∀ᶠ a in atTop, |Q.w (s a)|^N ≤ V.hitScale ρ a) :
    let η := fun a => min 1 |Q.X.samples Q.i (V.clock a)|
    Tendsto (V.hitScale η) atTop (𝓝 0) ∧
      (∀ᶠ a in atTop, 0 < V.hitScale η a ∧ V.hitScale η a ≤ 1) ∧
      ∀ᶠ a in atTop, (V.hitScale η a)^(N+1) ≤ V.hitScale ρ a := by
  obtain ⟨nz,c,hc,lim⟩ := Q.original_signed_limit negligible
  obtain ⟨_,_,_,_,_,small,_⟩ := Q.center.1
  have lim' : Tendsto (fun a => (Q.X.samples Q.i (V.index a) / Q.X.leadingSize Q.i nz (V.index a)) /
      (Q.w ∘ s) a ^ Q.r) atTop (𝓝 c) := by
    refine (lim.comp hs.tendsto_atTop).congr fun a => ?_
    rw [clock]
    rfl
  exact original_sample_scale_of_axis_limit Q.i Q.r (by have := Q.large; omega) nz V.index hits.strict
    (Q.w ∘ s) (small.comp hs.tendsto_atTop) hc lim' (V.hitScale ρ) N power

#print axioms original_field_cost

end PromotionCall
end InductionCases
end Hilbert16.CleanRoom
