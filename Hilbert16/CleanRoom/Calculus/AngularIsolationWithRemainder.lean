import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberLaterTerms
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalNewJoinCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.OwningSymbols.Pending.JoinCostThreshold
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The isolation sum with separately controlled remainder terms

The transition tail fixes the collar contribution. Each other child may
pay through its own exponent gap or through a smaller raw term at an
earlier cost. Source: 03-separation.tex:1053–1102,1378–1380;
04-calculus.tex:417–429,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.ChildIsolation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private isolationTransition_prefix_mem_atoms isolation_child_label_eq_castSucc isolationFormulaEvaluation
  isolation_readyFilter_of_atTop isolation_list_mapped_sum_le isolation_absent_collar_norm isolationTransition_child_mem_atoms
  from Hilbert16.CleanRoom.Calculus.NumberIsolationRate
/-- The non-leading terms can be controlled by their gap or by their
faster decay at an earlier band. -/
def WorkingCutRemainder {D : PacketData C} {R'' : PacketRequest m n k b}
    (S' : ControlledHistoryFamily D R'') (p : Fin m) (ell : Space m) (a δ κ : ℝ)
    (earlierReady : ℕ × ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 < K ∧
      ∀ᶠ x in readyFilter S'.family,
        earlierReady x → S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
        (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 →
        ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → t ≠ a →
          t < max 0 (childBudget a) + 1 →
          ∀ z ∈ ((S'.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
            z ∈ (S'.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) →
            ‖Complex.exp (((a - t : ℝ) : ℂ) * ((S'.family.test x.1).geometry.determination sign p).scale p z) *
              ((S'.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
              K * Real.exp (-(min (S'.geometry.epsilon p * δ / 16) κ) *
                (S'.family.test x.1).path.joinCost p x.2)

/-- Unnamed later terms need only be read when they contribute to the
canonical transition. On the collar their values may instead vanish. -/
def UnnamedLaterTermsVanish {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m) (ell : Space m) (a δ : ℝ) : Prop :=
  ∀ q sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a + δ ≤ t →
    t < max 0 (childBudget a) + 1 → (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∉ R.labels →
    ∀ z ∈ ((S.family.test q).geometry.room sign p).collar,
      z ∈ (S.evaluation q).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) →
      ((S.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z = 0

/-- The later-child estimate only uses a gap at the terms actually
paid by that estimate. The other children may be bounded using a
different cost or a preceding upgrade. -/
theorem WorkingCutRemainder.of_gap_and_other_or_zero {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m) (ell : Space m) (a δ κ : ℝ)
    (hp : p.val + 1 < m) (hδ : 0 < δ) (hzero : [] ∈ R.derivatives)
    (earlierReady : ℕ × ℝ → Prop)
    (unnamed : UnnamedLaterTermsVanish S p ell a δ)
    (other : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ x in readyFilter S.family,
        earlierReady x → S.bounds.threshold.Ready (S.family.test x.1).path x.2 →
        (S.family.test x.1).workingAnchor - R.backstep ≤ x.2 →
        ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → t ≠ a → t < a + δ →
          t < max 0 (childBudget a) + 1 →
          ∀ z ∈ ((S.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
            z ∈ (S.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) →
            ‖Complex.exp (((a - t : ℝ) : ℂ) * ((S.family.test x.1).geometry.determination sign p).scale p z) *
              ((S.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
              K * Real.exp (-(min (S.geometry.epsilon p * δ / 16) κ) *
                (S.family.test x.1).path.joinCost p x.2)) :
    WorkingCutRemainder S p ell a δ κ earlierReady := by
  obtain ⟨K, hK, later⟩ :=
    uniform_later_child_terms_decay_at S.bounds
      (lf := readyFilter S.family ⊓ 𝓟 {x | S.bounds.threshold.Ready (S.family.test x.1).path x.2}) inf_le_left
      (mem_inf_of_right (mem_principal_self _)) (ell := ell) hp a hzero (S.geometry.epsilon_positive p)
      (fun q => (S.geometry.epsilon_fixed q p).ge) δ hδ
  obtain ⟨M, hM, earlier⟩ := other
  refine ⟨max K M, hK.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_inf_principal.mp later, earlier] with x later earlier
  intro before ready forward sign t child different budget z collar time domain
  by_cases gap : a + δ ≤ t
  · have cost0 : 0 ≤ (S.family.test x.1).path.joinCost p x.2 := by
      rw [← time, FreePath.joinCost, FreePath.scale]
      exact div_nonneg (Real.exp_pos _).le
        ((S.family.test x.1).geometry.rates_positive sign p z.re collar.1.1).le
    by_cases named : (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈ R.labels
    · exact (later ready forward sign t gap named z collar time).trans
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) cost0))
          (Real.exp_pos _).le (hK.trans_le (le_max_left _ _)).le)
    · rw [unnamed x.1 sign t child gap budget named z collar domain, mul_zero, norm_zero]
      exact mul_nonneg (hK.trans_le (le_max_left _ _)).le (Real.exp_pos _).le
  · exact (earlier before ready forward sign t child different (lt_of_not_ge gap) budget z collar time domain).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem WorkingCutRemainder.of_gap_and_other {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m) (ell : Space m) (a δ κ : ℝ)
    (hp : p.val + 1 < m) (hδ : 0 < δ) (hzero : [] ∈ R.derivatives)
    (earlierReady : ℕ × ℝ → Prop)
    (labels : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a + δ ≤ t →
      t < max 0 (childBudget a) + 1 → (sign, PacketLabel.child p (prefixCoefficients ell p) t) ∈ R.labels)
    (other : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ x in readyFilter S.family,
        earlierReady x → S.bounds.threshold.Ready (S.family.test x.1).path x.2 →
        (S.family.test x.1).workingAnchor - R.backstep ≤ x.2 →
        ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → t ≠ a → t < a + δ →
          t < max 0 (childBudget a) + 1 →
          ∀ z ∈ ((S.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
            z ∈ (S.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) t) →
            ‖Complex.exp (((a - t : ℝ) : ℂ) * ((S.family.test x.1).geometry.determination sign p).scale p z) *
              ((S.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖ ≤
              K * Real.exp (-(min (S.geometry.epsilon p * δ / 16) κ) *
                (S.family.test x.1).path.joinCost p x.2)) :
    WorkingCutRemainder S p ell a δ κ earlierReady :=
  WorkingCutRemainder.of_gap_and_other_or_zero S p ell a δ κ hp hδ hzero earlierReady
    (fun _ sign t child gap budget absent => (absent (labels sign t child gap budget)).elim) other

theorem child_isolation_estimate_atNamedContours_withRemainder {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).RefinesExceptAngles R'')
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ)
    (earlierReady : ℕ × ℝ → Prop)
    (remainder : WorkingCutRemainder S' p ell a δ κ earlierReady) :
    ∃ (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q)
        (childIsolationFormula C sign p ell a) ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar))
      (K c : ℝ), 0 < K ∧ 0 < c ∧ c = isolationRate a (S'.geometry.epsilon p) δ κ ∧
      ∀ᶠ x in readyFilter S'.family,
        earlierReady x →
        S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
        (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
          ‖(evaluation x.1 sign).jet [] z‖ ≤
            K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2) := by
  have hzeroParent : [] ∈ P.request.derivatives := P.coupling.control.zeroth
  have hzeroChild : [] ∈ (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).derivatives := by
    exact hzeroParent
  have hlabels := hrefines.labels
  have hderivatives := hrefines.words
  have htransitions := hrefines.transitions
  have hzeroth : [] ∈ R''.derivatives := hderivatives hzeroChild
  let α := prefixCoefficients ell p
  let budget : ℝ := childBudget a
  let next : Fin m := ⟨p.val + 1, hp⟩
  have hspec : ∀ sign,
      (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈ R''.transitions := by
    intro sign
    apply htransitions
    have hmem : (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈
        (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).transitions := by
      dsimp [childRequestAtNamed, childRequestAt, budget, α]
      cases sign <;> simp
    exact hmem
  have hselectedLabel : ∀ sign,
      (sign, PacketLabel.child p α a) ∈ R''.labels := by
    intro sign
    apply hlabels
    have hmem : (sign, PacketLabel.child p α a) ∈
        (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).labels := by
      dsimp [childRequestAtNamed, childRequestAt, α]
      cases sign <;> simp
    exact hmem
  let Bnd := S'.bounds
  let Tr : ∀ sign, UniformTransition S'.family S'.evaluation
      (⟨sign, p, α, budget⟩ : TransitionRequest m) Bnd.threshold Bnd.constant :=
    fun sign => Bnd.transition (⟨sign, p, α, budget⟩ : TransitionRequest m) (hspec sign)
  have hDprefix : ∀ sign q,
      ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar) ⊆
        (S'.evaluation q).domain sign ⟨p.castSucc, α⟩ := by
    intro sign q z hz
    have hatom : PacketAtom.raw sign ⟨p.castSucc, α⟩ ∈
        (PacketFormula.transition (C := C) sign p α
          (Tr sign).truncation.terms.toList).atoms :=
      isolationTransition_prefix_mem_atoms sign p α (Tr sign).truncation.terms.toList
    have hzF := BandRoom.collar_subset_fringe ((S'.family.test q).geometry.room sign p) hz.1
    have hmem := ((Tr sign).evaluation q).atom_domains _ hatom ⟨hzF, hz.2⟩
    simpa [PacketAtom.domain] using hmem
  have hDchild : ∀ sign q,
      ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar) ⊆
        (S'.evaluation q).domain sign (PacketLabel.child p α a) := by
    intro sign q z hz
    have hin := collar_inward_next (S'.family.test q).geometry hp hz.1
    have hchildEq : PacketLabel.child p α a = ⟨next.castSucc, Fin.snoc α a⟩ := by
      simpa [α, next] using isolation_child_label_eq_castSucc hp a
    have hsel := hselectedLabel sign
    dsimp [α] at hsel
    rw [isolation_child_label_eq_castSucc hp a] at hsel
    rw [hchildEq]
    exact (Bnd.coverage q z hz.2).1 sign _
      (Or.inl ⟨next, _, rfl, hsel, hin.1, hin.2.2.le⟩)
  let isoEval : ∀ q sign, FormulaEvaluation (S'.evaluation q)
      (childIsolationFormula C sign p ell a)
      (((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar)) := fun q sign =>
    isolationFormulaEvaluation (S'.evaluation q) sign p ell a
      (fun z hz => hz.1.1) (hDprefix sign q) (hDchild sign q)
  let εlow : ℝ := S'.geometry.epsilon p
  have hεlow : 0 < εlow := S'.geometry.epsilon_positive p
  obtain ⟨Kchild, Kchild0, smallRemainder⟩ := remainder
  let cLater : ℝ := εlow * δ / 16
  have hcLater : 0 < cLater := div_pos (mul_pos hεlow hδ) (by norm_num)
  let cEarlier : ℝ := κ
  have hcEarlier : 0 < cEarlier := hκ
  let cTail : Bool → ℝ := fun sign =>
    (budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2)
  let cChild : ℝ := min cLater cEarlier
  let precision : ℝ := min (min (cTail true) (cTail false)) cChild
  let N : Bool → ℕ := fun sign => (Tr sign).truncation.terms.card
  let maxN : ℝ := max (N true : ℝ) (N false : ℝ)
  let constant : ℝ := Bnd.constant + maxN * Kchild
  have hbudget_gt : a < budget := by
    dsimp [budget, childBudget]
    exact lt_of_le_of_lt (le_max_left a 0) (lt_add_one _)
  have hcTail : ∀ sign, 0 < cTail sign := by
    intro sign
    exact mul_pos (sub_pos.mpr hbudget_gt)
      (div_pos (mul_pos (Real.exp_pos _) (S'.geometry.epsilon_positive p)) (by norm_num))
  have hprecPos : 0 < precision :=
    lt_min (lt_min (hcTail true) (hcTail false)) (lt_min hcLater hcEarlier)
  have hKchild0 : 0 ≤ Kchild := Kchild0.le
  have hconstPos : 0 < constant := by
    have hnn : 0 ≤ maxN * Kchild :=
      mul_nonneg (le_trans (Nat.cast_nonneg _) (le_max_left _ _)) hKchild0
    exact add_pos_of_pos_of_nonneg Bnd.constant_positive hnn
  have herrAtTop : ∀ᶠ u in atTop, S'.family.geometry_error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, S'.family.geometry_error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp S'.family.geometry_error.tends_zero).2 _
        (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  have herrEvent := isolation_readyFilter_of_atTop S'.family herrAtTop
  have hprecEq : precision = isolationRate a εlow δ κ := by
    change min (min ((budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2))
      ((budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2))) (min (εlow * δ / 16) κ) = _
    rw [min_self]
    try rfl
  refine ⟨isoEval, constant, precision, hconstPos, hprecPos, hprecEq, ?_⟩
  filter_upwards [smallRemainder, herrEvent] with x small huErr
  intro readyBefore huReady hwStart sign z hz hre
  let T := S'.family.test x.1
  let Ev := S'.evaluation x.1
  let G := T.geometry
  let Path := T.path
  have hstart : Path.start < z.re := by
    calc
      Path.start ≤ G.commonStart := G.path_start
      _ = (G.room sign p).start := (G.common_start sign p).symm
      _ < z.re := hz.1.1
  have hstartAtTime : Path.start < x.2 := by rw [← hre]; exact hstart
  have herror : G.error.value z.re ≤ 1 / 100 := by
    calc
      G.error.value z.re ≤ S'.family.geometry_error.value z.re :=
        S'.family.geometry_error_le_of_mem_room hz.1
      _ ≤ 1 / 100 := by
        rw [hre]
        exact huErr hstartAtTime
  have hrate : 0 < Path.rate p z.re := G.rates_positive sign p z.re hz.1.1
  have hwidth := G.collar_width_quarter sign p z.re hz.1.1
  have hthin := quarter_collar_is_thin (Path.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate
    (G.epsilon_positive p).le (G.error.nonnegative z.re) herror hwidth
  have hreadyZ : Bnd.threshold.Ready Path z.re := by
    rw [hre]
    exact huReady
  have hw : T.InWindow Bnd.threshold z.re := ⟨hre.symm ▸ hwStart, hreadyZ⟩
  let J : ℝ := Path.joinCost p z.re
  have hJdef : J = Path.joinCost p z.re := rfl
  have hJ0 : 0 ≤ J := by
    rw [hJdef, FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hJeq : J = Path.joinCost p x.2 := by
    rw [hJdef, hre]
  have hprecTail : precision ≤ cTail sign := by
    cases sign with
    | true =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_left (cTail true) (cTail false))
    | false =>
        exact (min_le_left (min (cTail true) (cTail false)) cChild).trans
          (min_le_right (cTail true) (cTail false))
  let margin : ℝ := Real.exp (-G.error.value z.re) * G.epsilon p / 2
  have htailRelax : Bnd.constant * Real.exp (-(budget - a) * margin * J) ≤
      Bnd.constant * Real.exp (-precision * J) := by
    have hExp : Real.exp (-((1 : ℝ) / 100)) ≤ Real.exp (-G.error.value z.re) :=
      Real.exp_le_exp.mpr (neg_le_neg herror)
    have hmargin : Real.exp (-((1 : ℝ) / 100)) * G.epsilon p / 2 ≤ margin := by
      have hmul := mul_le_mul_of_nonneg_right hExp (G.epsilon_positive p).le
      simpa [margin] using div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 2)
    have hεGeom : εlow = G.epsilon p := by
      change S'.geometry.epsilon p = (S'.family.test x.1).geometry.epsilon p
      exact (S'.geometry.epsilon_fixed x.1 p).symm
    have hscaled : cTail sign ≤ (budget - a) * margin := by
      have hmul := mul_le_mul_of_nonneg_left hmargin (sub_pos.mpr hbudget_gt).le
      calc
        cTail sign = (budget - a) * (Real.exp (-((1 : ℝ) / 100)) * G.epsilon p / 2) := by
          simp [cTail, hεGeom]
        _ ≤ (budget - a) * margin := by simpa [margin] using hmul
    have hprod : precision * J ≤ ((budget - a) * margin) * J :=
      mul_le_mul_of_nonneg_right (hprecTail.trans hscaled) hJ0
    have harg : -(budget - a) * margin * J ≤ -precision * J := by
      have hL : -(budget - a) * margin * J = -((budget - a) * margin * J) := by ring
      have hR : -precision * J = -(precision * J) := by ring
      rw [hL, hR]
      exact neg_le_neg hprod
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) Bnd.constant_positive.le
  let terms := (Tr sign).truncation.terms.toList
  let rem := terms.filter (· ≠ a)
  have hEach : ∀ t ∈ rem,
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
        Kchild * Real.exp (-precision * J) := by
    intro t ht
    have htne : t ≠ a := of_decide_eq_true (List.mem_filter.mp ht).2
    have htList : t ∈ terms := (List.mem_filter.mp ht).1
    have htFin : t ∈ (Tr sign).truncation.terms := Finset.mem_toList.mp htList
    obtain ⟨hchild, _⟩ := ((Tr sign).truncation.exact_terms t).mp htFin
    have hchild' : t ∈ C.tree.children sign p α := by
      simpa [Tr, α] using hchild
    have cutoff := (Tr sign).truncation_terms t htFin
    have domain : z ∈ Ev.domain sign (PacketLabel.child p α t) := by
      have atom := isolationTransition_child_mem_atoms (C := C) sign p α terms htList
      exact ((Tr sign).evaluation x.1).atom_domains _ atom
        ⟨BandRoom.collar_subset_fringe (G.room sign p) hz, hw⟩
    have read := small readyBefore huReady hwStart sign t hchild' htne cutoff z hz hre domain
    have weaker : Real.exp (-cChild * J) ≤ Real.exp (-precision * J) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hJ0
    have readAtPoint :
        ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤ Kchild * Real.exp (-cChild * J) := by
      simpa only [hJeq, cChild, cLater, cEarlier, εlow] using read
    exact readAtPoint.trans (mul_le_mul_of_nonneg_left weaker hKchild0)
  have hsumLe := isolation_list_mapped_sum_le rem
    (fun t => ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
      (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖) hEach
  have hlenR : (rem.length : ℝ) ≤ maxN := by
    have hlenNat : rem.length ≤ N sign := by
      simpa [rem, terms, N, Finset.length_toList] using
        List.length_filter_le (· ≠ a) (Tr sign).truncation.terms.toList
    have hcast : (rem.length : ℝ) ≤ (N sign : ℝ) := by exact_mod_cast hlenNat
    cases sign with
    | true => exact hcast.trans (le_max_left _ _)
    | false => exact hcast.trans (le_max_right _ _)
  have hsum2 : (rem.map fun t =>
      ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
        (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum ≤
      maxN * Kchild * Real.exp (-precision * J) := by
    calc
      _ ≤ (rem.length : ℝ) * (Kchild * Real.exp (-precision * J)) := hsumLe
      _ ≤ maxN * (Kchild * Real.exp (-precision * J)) :=
        mul_le_mul_of_nonneg_right hlenR
          (mul_nonneg hKchild0 (Real.exp_pos _).le)
      _ = maxN * Kchild * Real.exp (-precision * J) := by ring
  have hsplit : ‖(isoEval x.1 sign).jet [] z‖ ≤
      Bnd.constant * Real.exp (-(budget - a) * margin * J) +
        (rem.map fun t =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
            (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := by
    by_cases haMem : a ∈ (Tr sign).truncation.terms
    · simpa [margin, J, rem, terms] using
        childIsolation_of_uniform_transition sign p ell a budget Bnd.constant
          (Tr sign) x.1 (isoEval x.1 sign) hz ⟨hz, hw⟩ hthin
          haMem hzeroth hw (le_of_lt hbudget_gt)
          Bnd.constant_positive.le
    · have hcutoff : a < (Tr sign).truncation.cutoff :=
        lt_trans hbudget_gt (Tr sign).truncation.deeper
      have hmiss : a ∉ C.tree.children sign p α := by
        intro hchild
        have hchild' : a ∈ C.tree.children sign p α := by
          simpa [Tr, α] using hchild
        exact haMem (((Tr sign).truncation.exact_terms a).2 ⟨hchild', hcutoff⟩)
      have hnot : a ∉ (Tr sign).truncation.terms.toList := by
        intro ht
        exact haMem (Finset.mem_toList.mp ht)
      have hchildAtom : PacketAtom.raw sign (PacketLabel.child p α a) ∈
          (childIsolationFormula C sign p ell a).atoms := by
        simp [α, childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
          PacketFormula.atoms]
      have hzChild := (isoEval x.1 sign).atom_domains _ hchildAtom ⟨hz, hw⟩
      obtain ⟨_W, r, _, hzW, _, hlocal⟩ := (Ev.raw sign (PacketLabel.child p α a)).locally_represented
        z hzChild
      obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzChild⟩
      have hval0 := C.absent_raw sign p α a hmiss r (T.input z) hin
      have hchild0 : (Ev.raw sign (PacketLabel.child p α a)).jet [] z = 0 := by
        rw [hjets []]
        simp only [complexIndependentJet]
        exact hval0
      simpa [margin, J, rem, terms, α] using
        isolation_absent_collar_norm x.1 sign p ell a budget Bnd.constant
          (Tr sign) (isoEval x.1 sign) hz hthin hchild0 hnot hzeroth hw
          (le_of_lt hbudget_gt) Bnd.constant_positive.le
  have hfactor : Bnd.constant * Real.exp (-precision * J) +
      maxN * Kchild * Real.exp (-precision * J) = constant * Real.exp (-precision * J) := by
    simp only [constant]
    ring
  calc
    ‖(isoEval x.1 sign).jet [] z‖ ≤
        Bnd.constant * Real.exp (-(budget - a) * margin * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum := hsplit
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          (rem.map fun t =>
            ‖Complex.exp (((a - t : ℝ) : ℂ) * (G.determination sign p).scale p z) *
              (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖).sum :=
        add_le_add htailRelax le_rfl
    _ ≤ Bnd.constant * Real.exp (-precision * J) +
          maxN * Kchild * Real.exp (-precision * J) := add_le_add le_rfl hsum2
    _ = constant * Real.exp (-precision * J) := hfactor
    _ = constant * Real.exp (-precision * Path.joinCost p x.2) := by rw [hJeq]

/-- The selected request in a nested family pays the finite isolation demands. -/
theorem child_isolation_estimate_on_workingCut_withRemainder {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ)
    (earlierReady : ℕ × ℝ → Prop)
    (remainder : WorkingCutRemainder S' p ell a δ κ earlierReady) :
    ∃ (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q)
        (childIsolationFormula C sign p ell a) ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar))
      (K c : ℝ), 0 < K ∧ 0 < c ∧ c = isolationRate a (S'.geometry.epsilon p) δ κ ∧
      ∀ᶠ x in readyFilter S'.family,
        earlierReady x →
        S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
        (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
          ‖(evaluation x.1 sign).jet [] z‖ ≤
            K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2) := by
  exact child_isolation_estimate_atNamedContours_withRemainder P a hp S' requestAnglePos (childRequestAtNamed_refinesExceptAngles hrefines.exceptAngles)
    δ κ hδ hκ earlierReady remainder

open private piece_difference_isolation from Hilbert16.CleanRoom.Calculus.NumberNewJoinError

/-- The measured difference of the two coupled pieces at the newly
selected join, on the family's clock allowance. -/
def WorkingCutNewJoinError {D : PacketData C} {R : PacketRequest m n k b}
    (S : ControlledHistoryFamily D R) (p : Fin m) (ell : Space m) (a : ℝ)
    (hp : p.val + 1 < m) (δ κ clock : ℝ) : Prop :=
    ∃ H₀ : RateThreshold m, familyGate S.family H₀ ∧
      ClockValuesAtMost H₀ clock ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      c = isolationRate a (S.geometry.epsilon p) δ κ ∧
      ∀ H : RateThreshold m, ThresholdAbove S.family H H₀ →
      ∀ q sign (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation (S.evaluation q)
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          (((S.family.test q).geometry.room sign j).domain ∩
            (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) (z : ℂ),
        z ∈ ((S.family.test q).geometry.room sign p).collar →
        (S.family.test q).InWindow H z.re →
        ‖(piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
            (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S.family.test q).path.joinCost p z.re)

/-- Turn the split remainder bound on the actual collar into a common
fresh-join estimate at the working cut. -/
theorem exists_new_join_error_atNamedContours_withRemainder {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAtNamed C P.request p ell a requestAngle requestAnglePos).RefinesExceptAngles R'')
    (earlier : RateThreshold m) (earlierNames : familyGate S'.family earlier)
    {upgradeClock : ℝ} (earlierBound : ClockValuesAtMost earlier upgradeClock)
    {vNew vOwn : ℝ} (newClock : ClockValuesAtMost S'.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S'.family.threshold vOwn)
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ)
    (remainder : WorkingCutRemainder S' p ell a δ κ
      (fun x => earlier.Ready (S'.family.test x.1).path x.2)) :
    WorkingCutNewJoinError S' p ell a hp δ κ (max (max vOwn vNew) upgradeClock) := by
  classical
  obtain ⟨isoEval, K, c, hK, hc, hceq, hiso⟩ :=
    child_isolation_estimate_atNamedContours_withRemainder P a hp S' requestAnglePos hrefines
      δ κ hδ hκ _ remainder
  let bound : ℕ × ℝ → Prop := fun x =>
    earlier.Ready (S'.family.test x.1).path x.2 →
    S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
    (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
    z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
      ‖(isoEval x.1 sign).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2)
  obtain ⟨H₀, hgate, checkedClock, hbound⟩ :=
    (eventually_readyFilter_iff S'.family bound).mp hiso
  let joint : RateThreshold m :=
    ⟨H₀.comparisons ++ S'.bounds.threshold.comparisons ++ earlier.comparisons⟩
  refine ⟨joint, gate_append (gate_append hgate S'.bounds.threshold_expressions) earlierNames,
    clockValuesAtMost_append (clockValuesAtMost_append
      (clockValuesAtMost_of_clockWithin ownClock checkedClock) newClock) earlierBound, K, c, hK, hc, hceq, ?_⟩
  intro H hAbove q sign piece z hz hzready
  have hr := hAbove q z.re hzready.2
  have hready : H₀.Ready (S'.family.test q).path z.re :=
    fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
  have hw : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
    ⟨hzready.1, fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))⟩
  have earlierReady : earlier.Ready (S'.family.test q).path z.re :=
    fun e he => hr e (List.mem_append_right _ he)
  rw [piece_difference_isolation hp sign piece (isoEval q sign) hz hw]
  exact hbound q z.re (commonStart_lt_of_collar hz) hready earlierReady hw.2 hzready.1 sign z hz rfl

/-- The selected request in a nested family pays the finite isolation demands. -/
theorem exists_new_join_error_atWorkingCut_withRemainder {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (earlier : RateThreshold m) (earlierNames : familyGate S'.family earlier)
    {upgradeClock : ℝ} (earlierBound : ClockValuesAtMost earlier upgradeClock)
    {vNew vOwn : ℝ} (newClock : ClockValuesAtMost S'.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S'.family.threshold vOwn)
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ)
    (remainder : WorkingCutRemainder S' p ell a δ κ
      (fun x => earlier.Ready (S'.family.test x.1).path x.2)) :
    WorkingCutNewJoinError S' p ell a hp δ κ (max (max vOwn vNew) upgradeClock) := by
  exact exists_new_join_error_atNamedContours_withRemainder P a hp S' requestAnglePos (childRequestAtNamed_refinesExceptAngles hrefines.exceptAngles)
    earlier earlierNames earlierBound newClock ownClock δ κ hδ hκ remainder

#print axioms WorkingCutRemainder.of_gap_and_other_or_zero
#print axioms exists_new_join_error_atNamedContours_withRemainder
#print axioms exists_new_join_error_atWorkingCut_withRemainder

end Hilbert16.CleanRoom
