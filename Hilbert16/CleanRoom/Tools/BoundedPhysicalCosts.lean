import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.BoundedPhysicalLimit
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Power comparison of the center cost with the original field -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z I E : Endpoint source}

/-- A positive leading order gives vanishing original samples. -/
theorem leadingOrder.samples_tends_zero {i : Fin (X.d+1)} {p : ℕ}
    (order : leadingOrder X i p) (hp : 0 < p)
    (calculus : Packages.FormulaPacketClosure source) :
    Tendsto (X.samples i) atTop (𝓝 0) := by
  obtain ⟨nz,g,an,coeff,lower,_⟩ := order
  obtain ⟨ok,pos,_,_,formal,_⟩ := X.leading_normalization calculus i nz
  have zero : g X.b = 0 := by
    have read := lower 0 hp 0
    simpa only [iteratedFDeriv_zero_apply] using read
  have normLim := X.history.tendsto_coefficient_tracking (X.division i nz) ok pos an
    ((formal true).trans (coeff true))
    (Tracks.self tendsto_id X.anchors.ordinary_converges) (Eventually.of_forall X.anchors.admissible)
  rw [zero] at normLim
  have bound := monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)
  have absLim : Tendsto (fun a => |X.history.value (X.division i nz) (X.anchors.point a)|) atTop (𝓝 0) := by
    simpa only [abs_zero, Function.comp_apply, id_eq] using normLim.abs
  apply squeeze_zero_norm' _ absLim
  filter_upwards [bound] with a ha
  have read := X.division_value i nz (X.anchors.point a)
  have positive : 0 < X.leadingSize i nz a := Real.exp_pos _
  have product : X.samples i a =
      X.leadingSize i nz a * X.history.value (X.division i nz) (X.anchors.point a) := by
    rw [read]
    change X.samples i a = X.leadingSize i nz a * (X.samples i a / X.leadingSize i nz a)
    rw [mul_div_cancel₀ _ positive.ne']
  rw [Real.norm_eq_abs,product,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

/-- The nonzero center unit bounds the center monomial below in its
actual slot reading. -/
theorem unit_center_lower (E : Endpoint source) (i : Fin (E.d+1)) (l : ℕ) (hl : 0 < l)
    (unit : E.UnitAt i) (nz : ¬ (E.slots i).core.tree.array.IsZero) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in atTop,
      B * centerScale E i nz l a ^ (2*l) ≤ |E.samples i a| := by
  obtain ⟨c,hc,lim⟩ := E.unit_quotient i unit nz
  have pos := half_pos (norm_pos_iff.mpr hc)
  refine ⟨‖c‖/2,pos,?_⟩
  filter_upwards [lim.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hc)))] with a ha
  have scale : 0 < E.leadingSize i nz a := Real.exp_pos _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div] at ha
  change ‖c‖ / 2 < |E.samples i a| / |E.leadingSize i nz a| at ha
  rw [abs_of_pos scale] at ha
  rw [centerScale_pow E i nz hl]
  exact (lt_div_iff₀ scale).mp ha |>.le

/-- Fixed upper and lower powers of a nonnegative scale transfer a
center power estimate to the actual vanishing original value. -/
theorem power_compare_center {v h σ : ℕ → ℝ} {p q : ℕ} (hp : 0 < p)
    (pos : ∀ a, 0 ≤ σ a) (small : ∀ᶠ a in atTop, σ a ≤ 1)
    (vanish : Tendsto v atTop (𝓝 0))
    {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (upper : ∀ᶠ a in atTop, |v a| ≤ B * σ a ^ p)
    (lower : ∀ᶠ a in atTop, c * σ a ^ q ≤ |h a|) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, |v a| ^ K ≤ |h a| := by
  have lim : Tendsto (fun a => |v a| * B ^ q) atTop (𝓝 0) := by
    simpa using vanish.abs.mul_const (B ^ q)
  refine ⟨q+1,by omega,?_⟩
  filter_upwards [small,upper,lower,lim.eventually (gt_mem_nhds hc)] with a hs hu hl hv
  calc
    |v a| ^ (q+1) = |v a| * |v a| ^ q := by rw [pow_succ,mul_comm]
    _ ≤ |v a| * (B * σ a ^ p) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
    _ = (|v a| * B ^ q) * σ a ^ (p*q) := by rw [mul_pow,pow_mul,mul_assoc]
    _ ≤ c * σ a ^ q :=
      mul_le_mul hv.le (pow_le_pow_of_le_one (pos a) hs (by
        calc q = 1*q := by simp
             _ ≤ p*q := Nat.mul_le_mul_right q hp))
        (pow_nonneg (pos a) _) hc.le
    _ ≤ |h a| := hl

/-- The bounded physical Taylor limit bounds the output field by a
fixed power of its center scale. The center cost measured by the
center samples is then moderate in the original sample on that
same selected clock. -/
theorem bounded_physical_cost {i : Fin (X.d+1)} {p : ℕ}
    (high : 0 < p) (order : leadingOrder X i p) (calculus : Packages.FormulaPacketClosure source)
    {j : Fin (Z.d+1)} {l : ℕ} (hl : 0 < l) (s : ℕ → ℕ) (hs : StrictMono s)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (nzX : ¬ (X.slots i).core.tree.array.IsZero) (t : ℕ → ℕ) (ht : StrictMono t)
    {v : ℝ} (lim : Tendsto (fun a =>
      (X.samples i (s (C.index (t a))) / X.leadingSize i nzX (s (C.index (t a)))) /
        centerScale E (C.outputSlot j ok.1.slots) nz l (t a) ^ p) atTop (𝓝 v)) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop,
      |X.samples i (s (C.index (t a)))| ^ K ≤ |Z.samples j (C.index (t a))| := by
  let c := s ∘ C.index ∘ t
  let σ := centerScale E (C.outputSlot j ok.1.slots) nz l ∘ t
  let sample := X.samples i ∘ c
  have strict := hs.comp (ok.1.strict.comp ht)
  have vanish := (order.samples_tends_zero high calculus).comp strict.tendsto_atTop
  have leadingSmall := strict.tendsto_atTop.eventually
    (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nzX))
  have small := ht.tendsto_atTop.eventually
    (monomial_eventually_le E.field E.anchors (E.first_nonnegative _ nz))
  have scaleSmall : ∀ᶠ a in atTop, σ a ≤ 1 := by
    filter_upwards [small] with a ha
    have le : σ a ^ (2*l) ≤ 1 := by
      rw [show σ a ^ (2*l) = E.leadingSize (C.outputSlot j ok.1.slots) nz (t a) from
        centerScale_pow E _ nz hl _]
      exact (le_abs_self _).trans ha
    apply le_of_pow_le_pow_left₀ (by omega : 2*l ≠ 0) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using le
  have upper : ∀ᶠ a in atTop, |sample a| ≤ (|v|+1) * σ a ^ p := by
    filter_upwards [leadingSmall,lim.abs.eventually (gt_mem_nhds (lt_add_one |v|))] with a hs hu
    change |X.leadingSize i nzX (c a)| ≤ 1 at hs
    change |(sample a / X.leadingSize i nzX (c a)) / σ a ^ p| < |v|+1 at hu
    have aPos : 0 < X.leadingSize i nzX (c a) := Real.exp_pos _
    have σpos : 0 < σ a := centerScale_pos E _ nz l (t a)
    rw [abs_div,abs_div,abs_of_pos aPos,abs_of_pos (pow_pos σpos p)] at hu
    have le := (div_lt_iff₀ (pow_pos σpos p)).mp hu
    have le' := (div_lt_iff₀ aPos).mp le
    exact le'.le.trans (mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans hs))
  obtain ⟨B,hB,lower⟩ := unit_center_lower E (C.outputSlot j ok.1.slots) l hl unit nz
  have lower' : ∀ᶠ a in atTop, B * σ a ^ (2*l) ≤ |Z.samples j (C.index (t a))| := by
    filter_upwards [ht.tendsto_atTop.eventually lower] with a ha
    have read : E.samples (C.outputSlot j ok.1.slots) (t a) = Z.samples j (C.index (t a)) := by
      change (E.slots (C.outputSlot j ok.1.slots)).value (E.anchors.point (t a)) = _
      rw [ok.1.values j _ (E.anchors.admissible _),ok.1.exact_hit]
      rfl
    rwa [read] at ha
  exact power_compare_center high (fun _ => (centerScale_pos E _ nz l _).le) scaleSmall vanish
    (by positivity) hB upper lower'

#print axioms leadingOrder.samples_tends_zero
#print axioms unit_center_lower
#print axioms power_compare_center
#print axioms bounded_physical_cost

end Hilbert16.CleanRoom.InductionCases
