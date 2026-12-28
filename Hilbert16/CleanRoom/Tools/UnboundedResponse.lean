import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.TransversePhysicalLimit
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The physical limit at a center response with unbounded transverse ratio

The response of the visible center is given, together with the bound of its
scale by the transverse value. The transverse value is then the floor of the
center call, and the normalized scalar has the nonzero top Taylor coefficient
as its limit at the transverse width. Hence this case has no exact zeros, and
in the coarse mode the leading monomial is negligible on a subsequence.
Source: `05-elimination.tex:687–708,740–748,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z I E : Endpoint source}

/-- The center scale is small against the transverse value, at all constants.
Source: `05-elimination.tex:818–821`. -/
def UnboundedRatio (C : Segment Z I E) (hits : C.Hits) (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ a in atTop, K *
    (E.leadingSize (C.outputSlot j hits.slots) nz a) ^ (1 / (2 * (l : ℝ))) < |w (C.index a)|

/-- The other alternative: the transverse ratio is bounded on a subsequence.
Source: `05-elimination.tex:750–765`. -/
def BoundedRatio (C : Segment Z I E) (hits : C.Hits) (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ a in atTop, |w (C.index a)| ≤ K *
    (E.leadingSize (C.outputSlot j hits.slots) nz a) ^ (1 / (2 * (l : ℝ)))

theorem bounded_or_unbounded (C : Segment Z I E) (hits : C.Hits) (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero) :
    BoundedRatio C hits j l w nz ∨ UnboundedRatio C hits j l w nz := by
  by_cases small : BoundedRatio C hits j l w nz
  · exact .inl small
  · refine .inr fun K hK => ?_
    by_contra fails
    exact small ⟨K,hK,(not_eventually.mp fails).mono fun a h => not_lt.mp h⟩

theorem hits_samples (C : Segment Z I E) (h : C.Hits) (j : Fin (Z.d+1)) (a : ℕ) :
    E.samples (C.outputSlot j h.slots) a = Z.samples j (C.index a) := by
  change (E.slots (C.outputSlot j h.slots)).value (E.anchors.point a) =
    (Z.slots j).value (Z.anchors.point (C.index a))
  rw [h.values j _ (E.anchors.admissible a),h.exact_hit]

theorem UnboundedRatio.limit {C : Segment Z I E} {hits : C.Hits} {j : Fin (Z.d+1)} {l : ℕ}
    {w : ℕ → ℝ} {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (large : UnboundedRatio C hits j l w nz) :
    (∀ᶠ a in atTop, 0 < |w (C.index a)|) ∧
    Tendsto (fun a => centerScale E (C.outputSlot j hits.slots) nz l a / |w (C.index a)|) atTop (𝓝 0) := by
  let σ := centerScale E (C.outputSlot j hits.slots) nz l
  have positive : ∀ a, 0 < σ a := centerScale_pos _ _ _ _
  have wpos : ∀ᶠ a in atTop, 0 < |w (C.index a)| := by
    filter_upwards [large 1 zero_lt_one] with a ha
    exact (mul_pos zero_lt_one (positive a)).trans ha
  refine ⟨wpos,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [large (1/ε) (one_div_pos.mpr hε), wpos] with a ha hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (positive a).le hw.le)]
  apply (div_lt_iff₀ hw).mpr
  have bound : σ a / ε < |w (C.index a)| := by
    change 1 / ε * σ a < _ at ha
    simpa [div_eq_mul_inv,mul_comm] using ha
  exact mul_comm ε _ ▸ (div_lt_iff₀ hε).mp bound

/-- A negligible transverse value cannot dominate a visible center scale.
Source: `05-elimination.tex:740–748,818–821`. -/
theorem transverse_of_unbounded_response {C : Segment Z I E} (hits : C.Hits) {j : Fin (Z.d+1)} {l : ℕ}
    (hl : 0 < l) {mode : Mode} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (floor : floorChoice mode s w θ) (visible : Visible θ (Z.samples j))
    (unit : E.UnitAt (C.outputSlot j hits.slots))
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C hits j l w nz) : transverse mode s w θ := by
  rcases floor with direct | ⟨_,small⟩
  · exact direct
  exfalso
  let i := C.outputSlot j hits.slots
  let σ := centerScale E i nz l
  let θ' := alongFloor θ C.index hits.strict
  have visible' : Visible θ' (E.samples i) := by
    obtain ⟨N,hN,bound⟩ := visible.reindex C.index hits.strict
    refine ⟨N,hN,?_⟩
    filter_upwards [bound] with a ha
    rw [hits_samples C hits]
    exact ha
  have small' := negligible_reindex small C.index hits.strict
  have large : ∀ᶠ a in atTop, σ a < |w (C.index a)| := by
    filter_upwards [unbounded 1 zero_lt_one] with a ha
    rw [one_mul] at ha
    exact ha
  obtain ⟨B,hB,bound⟩ := unit_center_bound E i l hl unit nz
  have loss : Tendsto (fun a => B * θ'.value a) atTop (𝓝 0) := by
    simpa using θ'.tends_zero.const_mul B
  apply visible'.not_negligible
  intro N
  filter_upwards [large,bound,small' (N+1),small' 1,
    loss.eventually (gt_mem_nhds zero_lt_one)] with a hlarge hbound hsmall hunit hloss
  rw [Real.norm_eq_abs] at hsmall hunit
  change |w (C.index a)| ≤ θ'.value a ^ (N+1) at hsmall
  change |w (C.index a)| ≤ θ'.value a ^ 1 at hunit
  rw [Real.norm_eq_abs]
  have hw : |w (C.index a)| ≤ 1 := (by simpa using hunit : |w (C.index a)| ≤ θ'.value a).trans (θ'.small a)
  calc
    |E.samples i a| ≤ B * σ a ^ (2*l) := hbound
    _ ≤ B * |w (C.index a)| ^ (2*l) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (centerScale_pos E i nz l a).le hlarge.le _) (by linarith)
    _ ≤ B * |w (C.index a)| := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg _) hw (by omega : 1 ≤ 2*l)
    _ ≤ B * θ'.value a ^ (N+1) := mul_le_mul_of_nonneg_left hsmall (by linarith)
    _ = (B * θ'.value a) * θ'.value a ^ N := by rw [pow_succ]; ring
    _ ≤ θ'.value a ^ N := mul_le_of_le_one_left (pow_nonneg (θ'.positive a).le _) hloss.le

/-- The normalized scalar at the transverse width.
Source: `05-elimination.tex:818–834`. -/
theorem unbounded_response_limit {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p)
    {mode : Mode} {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p mode Z j l s w θ)
    (seen : Visible θ (Z.samples j)) {C : Segment Z I E} (hits : C.Hits)
    (unit : E.UnitAt (C.outputSlot j hits.slots))
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C hits j l w nz) :
    transverse mode s w θ ∧ ∃ (v : ℕ → ℕ), StrictMono v ∧
      ∃ (nz : ¬ (X.slots i).core.tree.array.IsZero) (c : ℝ), c ≠ 0 ∧
        Tendsto (fun a => (X.samples i (s (v a)) / X.leadingSize i nz (s (v a))) /
          θ.value (v a) ^ p) atTop (𝓝 c) := by
  obtain ⟨projection,floor,_⟩ := call
  have hl := projection.2.2.2.1
  have width := transverse_of_unbounded_response hits hl floor seen unit unbounded
  let slot := C.outputSlot j hits.slots
  let σ := centerScale E slot nz l
  obtain ⟨C₀,hC,bound⟩ := unit_center_bound E slot l hl unit nz
  have cent : ∀ᶠ a in atTop, |Z.samples j (C.index a)| ≤ C₀ * σ a ^ (2*l) := by
    filter_upwards [bound] with a ha
    rw [← hits_samples C hits]
    exact ha
  exact ⟨width, projection.transverse_physical_limit high θ width.1
    C.index hits.strict σ (fun a => (centerScale_pos E slot nz l a).le)
    (by simpa only [width.1] using unbounded.limit.2) hC cent⟩

/-- There are no exact zeros in this case. Source: `05-elimination.tex:827–834`. -/
theorem unbounded_response_not_zero {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p)
    (zeros : asks X i .zeros) {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p .zeros Z j l s w θ)
    (seen : Visible θ (Z.samples j)) {C : Segment Z I E} (hits : C.Hits)
    (unit : E.UnitAt (C.outputSlot j hits.slots))
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C hits j l w nz) : False := by
  obtain ⟨_,v,_,xNZ,c,hc,limit⟩ := unbounded_response_limit high call seen hits unit unbounded
  obtain ⟨a,hn⟩ := (limit.eventually_ne hc).exists
  apply hn
  simp [show X.samples i (s (v a)) = 0 from zeros _]

/-- In the coarse mode the leading monomial is negligible on a subsequence.
Source: `05-elimination.tex:687–708,818–834`. -/
theorem unbounded_response_leading {i : Fin (X.d+1)} {p : ℕ} (high : 1 < p) {δ : NumericalWidth}
    (tiny : asks X i (.coarse δ)) {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ}
    {w : ℕ → ℝ} {θ : NumericalWidth} (call : centerCall X i p (.coarse δ) Z j l s w θ)
    (seen : Visible θ (Z.samples j)) {C : Segment Z I E} (hits : C.Hits)
    (unit : E.UnitAt (C.outputSlot j hits.slots))
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C hits j l w nz) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t), 0 < t 0 ∧
      ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
        FloorNegligible (alongFloor δ t ht) (X.leadingSize i nz ∘ t) := by
  obtain ⟨width,v,hv,nz,c,hc,limit⟩ := unbounded_response_limit high call seen hits unit unbounded
  have strict := call.1.2.1.comp hv
  have visible : Visible (alongFloor δ (s ∘ v) strict) (θ.value ∘ v) := by
    obtain ⟨equal,zero | ⟨δ',hs,kind,old⟩⟩ := width
    · cases zero
    · rcases kind with bad | same
      · cases bad
      · cases Mode.coarse.inj same
        obtain ⟨N,hN,bound⟩ := old
        refine ⟨N,hN,?_⟩
        filter_upwards [hv.tendsto_atTop.eventually bound] with a ha
        change δ.value (s (v a)) ^ N ≤ |θ.value (v a)|
        rw [equal,abs_abs]
        exact ha
  let normalized (a : ℕ) := X.samples i (s (v a)) / X.leadingSize i nz (s (v a))
  have factor : ∀ᶠ a in atTop, X.samples i (s (v a)) =
      X.leadingSize i nz (s (v a)) * normalized a := by
    refine Eventually.of_forall fun a => ?_
    have hn : X.leadingSize i nz (s (v a)) ≠ 0 := Real.exp_ne_zero _
    dsimp only [normalized]
    field_simp [hn]
  have negligible := VisibleCenter.leading_negligible_of_promoted_limit
    (fun a => θ.positive (v a)) visible hc limit factor
      (negligible_reindex (show FloorNegligible δ (X.samples i) from tiny) (s ∘ v) strict)
  have hs : StrictMono Nat.succ := fun _ _ h => Nat.succ_lt_succ h
  have ht := strict.comp hs
  refine ⟨(s ∘ v) ∘ Nat.succ,ht,(Nat.zero_le ((s ∘ v) 0)).trans_lt (strict Nat.zero_lt_one),fun _ => ?_⟩
  exact negligible_reindex negligible Nat.succ hs

#print axioms UnboundedRatio.limit
#print axioms transverse_of_unbounded_response
#print axioms unbounded_response_limit
#print axioms unbounded_response_not_zero
#print axioms unbounded_response_leading

end Hilbert16.CleanRoom.InductionCases
