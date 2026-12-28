import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.CenterOrder
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExistsFloor
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotedExit
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse scale of the visible center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Z I E : Endpoint source}

/-- The absence of a bounded realization makes the ratio unbounded on
any particular visible realization, with the transverse samples read
on the composite clock of that very segment. -/
theorem unbounded_scale (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (control : ∀ order : ℕ, ∃ D : PrefixData I,
      L.Controlled D (fun a => min 1 |Z.samples j (C.clock a)|) order none)
    (unbounded : ¬ boundedRatio Z j l w)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero)
    {K : ℝ} (pos : 0 < K) :
    ∀ᶠ a in atTop, K * (E.leadingSize (C.outputSlot j ok.1.slots) nz a) ^
      (1 / (2 * (l : ℝ))) < |w (C.index a)| := by
  by_contra absent
  apply unbounded
  apply I.reached
  apply E.reached
  refine ⟨C,r,L,ok,unit,control,nz,K,pos,?_⟩
  exact fun h => absent (h.mono fun _ ha => lt_of_not_ge ha)

/-- The positive root of the leading monomial is the center scale. -/
def centerScale (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (l : ℕ) (a : ℕ) : ℝ :=
  (E.leadingSize i nz a) ^ (1 / (2 * (l : ℝ)))

theorem centerScale_pos (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (l : ℕ) (a : ℕ) :
    0 < centerScale E i nz l a := Real.rpow_pos_of_pos (Real.exp_pos _) _

theorem centerScale_pow (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) {l : ℕ} (hl : 0 < l) (a : ℕ) :
    centerScale E i nz l a ^ (2*l) = E.leadingSize i nz a := by
  have positive : 0 < E.leadingSize i nz a := Real.exp_pos _
  unfold centerScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul positive.le]
  push_cast
  have ne : (l : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne), Real.rpow_one]

/-- The smaller center scale is negligible relative to the transverse
value on the selected realization. -/
theorem unbounded_ratio (j : Fin (Z.d+1)) (l : ℕ) (w : ℕ → ℝ)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (control : ∀ order : ℕ, ∃ D : PrefixData I,
      L.Controlled D (fun a => min 1 |Z.samples j (C.clock a)|) order none)
    (unbounded : ¬ boundedRatio Z j l w)
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero) :
    (∀ᶠ a in atTop, 0 < |w (C.index a)|) ∧
    Tendsto (fun a => centerScale E (C.outputSlot j ok.1.slots) nz l a / |w (C.index a)|)
      atTop (𝓝 0) := by
  let σ := centerScale E (C.outputSlot j ok.1.slots) nz l
  have large {K : ℝ} (hK : 0 < K) : ∀ᶠ a in atTop, K * σ a < |w (C.index a)| :=
    unbounded_scale j l w C r L ok unit control unbounded nz hK
  have positive : ∀ a, 0 < σ a := centerScale_pos _ _ _ _
  have wpos : ∀ᶠ a in atTop, 0 < |w (C.index a)| := by
    filter_upwards [large zero_lt_one] with a ha
    exact (mul_pos zero_lt_one (positive a)).trans ha
  refine ⟨wpos,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [large (one_div_pos.mpr hε), wpos] with a ha hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (positive a).le hw.le)]
  apply (div_lt_iff₀ hw).mpr
  have bound : σ a / ε < |w (C.index a)| := by simpa [div_eq_mul_inv,mul_comm] using ha
  exact mul_comm ε _ ▸ (div_lt_iff₀ hε).mp bound

/-- The normalized unit gives a fixed upper bound on the center
samples by the appropriate even power of the center scale. -/
theorem unit_center_bound (E : Endpoint source) (i : Fin (E.d+1)) (l : ℕ) (hl : 0 < l)
    (unit : E.UnitAt i) (nz : ¬ (E.slots i).core.tree.array.IsZero) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ a in atTop,
      |E.samples i a| ≤ B * centerScale E i nz l a ^ (2*l) := by
  obtain ⟨c,_,lim⟩ := E.unit_quotient i unit nz
  refine ⟨‖c‖ + 1, by linarith [norm_nonneg c], ?_⟩
  filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with a ha
  have positive : 0 < E.field.monomial (E.firstExponent i nz) (E.anchors.point a) := Real.exp_pos _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos positive] at ha
  rw [centerScale_pow E i nz hl]
  exact (div_lt_iff₀ positive).mp ha |>.le

/-- The competing inherited-floor alternative is impossible in the
unbounded-ratio case. A negligible transverse input would force the
center samples themselves to be negligible on their visible clock. -/
theorem transverse_of_unbounded (j : Fin (Z.d+1)) (l : ℕ) (hl : 0 < l)
    (mode : Mode) (s : ℕ → ℕ) (w : ℕ → ℝ) (θ : NumericalWidth)
    (floor : floorChoice mode s w θ) (visible : Visible θ (Z.samples j))
    (output : VisibleOutput Z j) (unbounded : ¬ boundedRatio Z j l w) :
    transverse mode s w θ := by
  rcases floor with direct | ⟨_,small⟩
  · exact direct
  exfalso
  obtain ⟨TagI,mI,kI,nI,dI,FI,bI,YI,BI,HI,
    TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,C,r,L,ok,unit,control⟩ := output
  let E := HE.endpoint
  let I := HI.endpoint
  let i := C.outputSlot j ok.1.slots
  let nz := unit.choose
  let σ := centerScale E i nz l
  let θ' := alongFloor θ C.index ok.1.strict
  have samples (a : ℕ) : E.samples i a = Z.samples j (C.index a) := by
    change (E.slots i).value (E.anchors.point a) = (Z.slots j).value (Z.anchors.point (C.index a))
    rw [ok.1.values j _ (E.anchors.admissible a), ok.1.exact_hit]
  have visible' : Visible θ' (E.samples i) := by
    obtain ⟨N,hN,bound⟩ := visible.reindex C.index ok.1.strict
    refine ⟨N,hN,?_⟩
    filter_upwards [bound] with a ha
    rw [samples]
    exact ha
  have small' := negligible_reindex small C.index ok.1.strict
  have large : ∀ᶠ a in atTop, σ a < |w (C.index a)| := by
    simpa [σ,centerScale,i] using unbounded_scale j l w C r L ok unit control unbounded nz zero_lt_one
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

/-- Visibility at the transverse floor gives a power lower bound on
the center scale even when the transverse value dominates it. -/
theorem centerScale_power_lower (j : Fin (Z.d+1)) (l : ℕ) (hl : 0 < l)
    (w : ℕ → ℝ) (θ : NumericalWidth) (floor : ∀ a, θ.value a = |w a|)
    (visible : Visible θ (Z.samples j)) (C : Segment Z I E) (r : ℕ)
    (L : Layout C 0 r) (ok : L.Regular) (unit : E.UnitAt (C.outputSlot j ok.1.slots))
    (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop,
      |w (C.index a)| ^ K ≤ centerScale E (C.outputSlot j ok.1.slots) nz l a := by
  let i := C.outputSlot j ok.1.slots
  let σ := centerScale E i nz l
  obtain ⟨K,hK,vis⟩ := visible
  obtain ⟨B,hB,bound⟩ := unit_center_bound E i l hl unit nz
  have samples (a : ℕ) : E.samples i a = Z.samples j (C.index a) := by
    change (E.slots i).value (E.anchors.point a) = (Z.slots j).value (Z.anchors.point (C.index a))
    rw [ok.1.values j _ (E.anchors.admissible a), ok.1.exact_hit]
  have loss : Tendsto (fun a => B * θ.value (C.index a)) atTop (𝓝 0) := by
    simpa using (θ.tends_zero.comp ok.1.strict.tendsto_atTop).const_mul B
  refine ⟨K+1,by omega,?_⟩
  filter_upwards [ok.1.strict.tendsto_atTop.eventually vis,bound,
    loss.eventually (gt_mem_nhds zero_lt_one)] with a hv hb small
  rw [← floor]
  let ρ := θ.value (C.index a)
  have low : ρ ^ K ≤ B * σ a ^ (2*l) := hv.trans (samples a ▸ hb)
  by_cases hs : σ a ≤ 1
  · calc
      ρ ^ (K+1) = ρ * ρ ^ K := by rw [pow_succ,mul_comm]
      _ ≤ ρ * (B * σ a ^ (2*l)) := mul_le_mul_of_nonneg_left low (θ.positive _).le
      _ = (B * ρ) * σ a ^ (2*l) := by ring
      _ ≤ σ a ^ (2*l) := mul_le_of_le_one_left (pow_nonneg (centerScale_pos E i nz l a).le _) small.le
      _ ≤ σ a := by
        simpa only [pow_one] using pow_le_pow_of_le_one (centerScale_pos E i nz l a).le hs
          (by omega : 1 ≤ 2*l)
  · exact (pow_le_one₀ (θ.positive _).le (θ.small _)).trans (lt_of_not_ge hs).le

/-- The selected transverse width has an exact numerical flag plan
on the completed visible center chart, with its composite clock. The
further task is to place this plan on the common retested histories. -/
theorem transverse_floor_plan (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r)
    (ok : L.Regular) (w : ℕ → ℝ) (θ : NumericalWidth)
    (floor : ∀ a, θ.value a = |w a|) :
    ∃ R : FloorPlan E, R.Realizes (Segment.identity E) (alongFloor θ C.index ok.1.strict) ∧
      ∀ a, R.value a = |w (C.index (R.extension.subsequence a))| := by
  obtain ⟨R,realizes,values⟩ := FloorPlan.exists_realization (Segment.identity E)
    (alongFloor θ C.index ok.1.strict)
  refine ⟨R,realizes,fun a => ?_⟩
  have eq := values a
  change R.value a = θ.value (C.index (R.extension.subsequence a)) at eq
  exact eq.trans (floor _)

#print axioms transverse_floor_plan

/-- A nonzero numerical limit at the actual first monomial detects a
unit, with its normalizing division supplied by formula closure. -/
theorem unit_of_quotient_limit (calculus : Packages.FormulaPacketClosure source)
    (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) {c : ℂ} (nonzero : c ≠ 0)
    (lim : Tendsto (fun a => ((E.samples i a / E.leadingSize i nz a : ℝ) : ℂ)) atTop (𝓝 c)) :
    E.UnitAt i := by
  obtain ⟨ok,pos,_,⟨L⟩,_,actual⟩ := E.leading_normalization calculus i nz
  let R := (E.history.packet (E.division i nz)).get ok
  have res := E.history.packet_result _ (Option.some_get ok).symm
  have limR : Tendsto (fun a => (R.value (E.anchors.point a) : ℂ)) atTop (𝓝 c) := by
    apply lim.congr'
    filter_upwards [PacketFormula.result_tail E.slots E.anchors res] with a ha
    change ((E.samples i a / E.leadingSize i nz a : ℝ) : ℂ) = _
    have eq : E.samples i a = E.leadingSize i nz a * R.value (E.anchors.point a) := actual _ ha
    have positive : 0 < E.leadingSize i nz a := Real.exp_pos _
    rw [eq,mul_div_cancel_left₀ _ positive.ne']
  refine ⟨nz,ok,pos,fun sign => ?_⟩
  have other := limit_at_anchors (P := E.field) (A := E.anchors) res.1 L sign
  exact ⟨(tendsto_nhds_unique other limR) ▸ nonzero, other⟩

/-- A promotion cannot consume a residual on a layout with no exogenous
inputs. It first needs an enlarged center layout. -/
theorem no_promotion_zero_exogenous {X J D : Endpoint source}
    {C : Segment Z J D} {r : ℕ} {L : Layout C 0 r} (R : LiftRequest X I L) :
    R.mode.fresh = 1 := by
  cases R.mode with
  | thickness => rfl
  | promotion _ _ _ ξ => exact Fin.elim0 ξ

/-- The constant center family can be lifted by a calibrated promotion
once one exogenous residual has been inserted and its logarithmic
Schur estimate holds to every order of smallness. The promoted layout
has consumed the single exogenous coordinate. -/
theorem calibrated_promotion_lift (origin : RootCertificate P A)
    (lift : Packages.EliminationLift origin) {X I Y J D : Endpoint origin.prepared}
    {C : Segment Y J D} {r : ℕ} {L : Layout C 1 r} (R : LiftRequest X I L)
    (powers : Powers) (order accuracy : ℕ) (promotion : R.mode.promoted = 1)
    (moderate : R.Moderate powers order) (calibrated : R.Calibrated)
    (precise : ∀ t, R.CalibratedAt t)
    (schur : ∀ t, R.SchurAt powers (max order 2 + 1) t) :
    Reached origin.prepared fun E =>
      ∃ (V : Segment X I E) (M : Layout V 0 (r+1)),
        R.keeps M ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
        LiftRequest.moderateOutput V R.ambientReferenceTransverse ∧
        ∃ profile : PrefixData I,
          PrefixInvariant V profile R.ambientReferenceTransverse order ∧
          M.Bounds (R.ambientReferenceTransverse ∘ I.indexAt E V.earlier) order
            (profile.powers profile.shape.length) none ∧
          R.Corrected M R.ambientReferenceTransverse powers
            (profile.powers profile.shape.length) accuracy := by
  obtain ⟨threshold,run⟩ := lift order powers
  obtain ⟨N,trial,result⟩ := run (fun _ => D) (fun _ => C) (fun _ => L) (fun _ => R)
    (fun _ => rfl) (fun _ => rfl) (fun _ => moderate) threshold accuracy
  obtain ⟨TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,V,e',r',M,keeps,_,_,_,valid,paid,_,cond⟩ := result
  have dims := keeps.choose_spec
  have ez : e' = 0 := by
    have eq := dims.1
    rw [promotion] at eq
    omega
  have rz : r' = r+1 := by
    have eq := dims.2.1
    rw [promotion] at eq
    exact eq
  subst e'
  subst r'
  obtain ⟨profile,invariant,bound,correction⟩ := cond (Or.inr ⟨le_rfl,schur⟩)
  apply HE.endpoint.reached
  exact ⟨V,M,keeps,valid,paid calibrated,profile,invariant,bound,
    (correction calibrated).2 accuracy le_rfl (precise (threshold+accuracy))⟩

#print axioms calibrated_promotion_lift

/-- The Taylor readings of a promoted center on a completed chart.
The normalized quotient refers to the first exponent of the actual
output slot. -/
structure PromotedCenterReadings (E : Endpoint source) (i : Fin (E.d+1)) (p l : ℕ) where
  Y : Endpoint source
  slot : Fin (Y.d+1)
  z : Fin Y.n
  x : ℕ → Space (Y.n+Y.k)
  h : ℕ → ℝ
  scale : ℕ → ℝ
  transverse : ℕ → ℝ
  topLimit : ℝ
  signLimit : ℝ
  derivativeBound : ℝ
  centerBound : ℝ
  nonzero : ¬ (E.slots i).core.tree.array.IsZero
  high : 1 < p
  multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l
  positive : 0 < l
  segment : ∀ a, ∀ t ∈ uIcc (0 : ℝ) (h a),
    coordinateLine (Fin.castAdd Y.k z) (x a) 1 t ∈ (Y.slots slot).core.realDomain
  bound : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (h a),
    |ambientJet (List.replicate (p+1) (Fin.castAdd Y.k z)) (Y.slots slot).value
      (coordinateLine (Fin.castAdd Y.k z) (x a) 1 t)| ≤ derivativeBound
  gap : ∀ a, ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
    (Y.slots slot).value (x a) = 0
  small : Tendsto h atTop (𝓝 0)
  input : Tendsto (fun a => ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z))
    (Y.slots slot).value (coordinateLine (Fin.castAdd Y.k z) (x a) 1 (h a)) /
      transverse a) atTop (𝓝 signLimit)
  top_nonzero : topLimit ≠ 0
  top : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd Y.k z))
    (Y.slots slot).value (x a)) atTop (𝓝 topLimit)
  sign_nonzero : signLimit ≠ 0
  transverse_pos : ∀ a, 0 < transverse a
  scale_nonneg : ∀ a, 0 ≤ scale a
  ratio : Tendsto (fun a => scale a / transverse a) atTop (𝓝 0)
  constant : 1 ≤ centerBound
  center : ∀ᶠ a in atTop,
    Y.history.value ((PacketFormula.base slot).centerSum z p l (p-1)) (x a) ≤
      centerBound * scale a ^ (2*l)
  quotient : ∀ᶠ a in atTop, E.samples i a / E.leadingSize i nonzero a =
    (Y.slots slot).value (coordinateLine (Fin.castAdd Y.k z) (x a) 1 (h a)) / transverse a ^ p

/-- The surviving top derivative gives a unit at the actual output of
the promoted calculation. -/
theorem PromotedCenterReadings.unit {E : Endpoint source} {i : Fin (E.d+1)} {p l : ℕ}
    (R : PromotedCenterReadings E i p l) (calculus : Packages.FormulaPacketClosure source) :
    E.UnitAt i := by
  obtain ⟨lim,_⟩ := R.Y.promoted_limit R.slot R.z R.high R.multiple R.positive
    R.x R.h R.scale R.transverse R.segment R.bound R.gap R.small R.input R.top_nonzero
    R.top R.sign_nonzero R.transverse_pos R.scale_nonneg R.ratio R.constant R.center
  let c := R.topLimit * (R.topLimit⁻¹ * R.signLimit) ^ p / (p.factorial : ℝ)
  have nonzero : c ≠ 0 := div_ne_zero (mul_ne_zero R.top_nonzero
    (pow_ne_zero _ (mul_ne_zero (inv_ne_zero R.top_nonzero) R.sign_nonzero)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have lim' : Tendsto (fun a => E.samples i a / E.leadingSize i R.nonzero a) atTop (𝓝 c) :=
    lim.congr' (R.quotient.mono fun _ eq => eq.symm)
  exact unit_of_quotient_limit calculus E i R.nonzero (Complex.ofReal_ne_zero.mpr nonzero)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp lim')

variable (origin : RootCertificate P A)

/-- The calibrated promotion of the added transverse residual extends
the actual visible center recipe. Its completed chart has a regular
layout and the Taylor readings of the promoted exit. -/
def UnboundedPromotionReplay : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p δ, 1 < p →
    active X i (.visible δ) p → ∀ Z j l s w θ,
    projected X i p Z j l s w → transverse (.visible δ) s w θ → Visible θ (Z.samples j) →
    ∀ {I E : Endpoint origin.prepared} (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r)
      (ok : L.Regular) (nz : ¬ (E.slots (C.outputSlot j ok.1.slots)).core.tree.array.IsZero),
      E.UnitAt (C.outputSlot j ok.1.slots) →
      (∀ order : ℕ, ∃ D : PrefixData I,
        L.Controlled D (fun a => min 1 |Z.samples j (C.clock a)|) order none) →
      (∀ᶠ a in atTop, 0 < |w (C.index a)|) →
      Tendsto (fun a => centerScale E (C.outputSlot j ok.1.slots) nz l a / |w (C.index a)|)
        atTop (𝓝 0) →
      (∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop,
        |w (C.index a)| ^ K ≤ centerScale E (C.outputSlot j ok.1.slots) nz l a) →
      Reached origin.prepared fun J => Reached origin.prepared fun D =>
        ∃ (V : Segment X J D) (r' : ℕ) (M : Layout V 0 r') (good : M.Regular),
          (∀ order : ℕ, ∃ profile : PrefixData J,
            M.Controlled profile (fun a => min 1 |X.samples i (V.clock a)|) order none) ∧
          Nonempty (PromotedCenterReadings D (V.outputSlot i good.1.slots) p l)

/-- The visible unbounded-ratio assertion follows from the calibrated
promotion and its exact Taylor readings. -/
theorem unbounded_visible_of_replay (replay : UnboundedPromotionReplay origin) :
    available origin → ∀ (X : Endpoint origin.prepared) i p mode,
      (∃ δ, mode = .visible δ) → 1 < p → active X i mode p → ∀ Z j l s w θ,
      centerCall X i p mode Z j l s w θ → Visible θ (Z.samples j) →
      VisibleOutput Z j → ¬ boundedRatio Z j l w → answer X i mode := by
  intro given X i p mode only high act Z j l s w θ call visible output unbounded
  obtain ⟨δ,rfl⟩ := only
  obtain ⟨projection,floor,_⟩ := call
  have hl := projection.2.2.2.1
  have transverse := transverse_of_unbounded j l hl (.visible δ) s w θ floor visible output unbounded
  obtain ⟨TagI,mI,kI,nI,dI,FI,bI,YI,BI,HI,
    TagE,mE,kE,nE,dE,FE,bE,YE,BE,HE,C,r,L,ok,unit,control⟩ := output
  let nz := unit.choose
  obtain ⟨positive,ratio⟩ := unbounded_ratio j l w C r L ok unit control unbounded nz
  have lower := centerScale_power_lower j l hl w θ transverse.1 visible C r L ok unit nz
  obtain ⟨TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    TagD,mD,kD,nD,dD,FD,bD,YD,BD,HD,V,r',M,good,controlled,⟨readings⟩⟩ :=
    replay given X i p δ high act Z j l s w θ projection transverse visible C r L ok nz
      unit control positive ratio lower
  change VisibleOutput X i
  apply HJ.endpoint.reached
  apply HD.endpoint.reached
  exact ⟨V,r',M,good,readings.unit given.1,controlled⟩

#print axioms PromotedCenterReadings.unit
#print axioms unbounded_visible_of_replay

#print axioms centerScale_power_lower
#print axioms unit_of_quotient_limit
#print axioms no_promotion_zero_exogenous

#print axioms transverse_of_unbounded

#print axioms unbounded_scale
#print axioms unbounded_ratio
#print axioms unit_center_bound

end Hilbert16.CleanRoom.InductionCases
