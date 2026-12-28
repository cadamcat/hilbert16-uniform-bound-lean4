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
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberLaterTerms
import Hilbert16.CleanRoom.Calculus.NumberNewJoinError
import Hilbert16.CleanRoom.Calculus.TerminalEarlierTermsCut
import Hilbert16.CleanRoom.Calculus.TerminalNewJoinClock
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.OwningSymbols.Pending.JoinCostThreshold
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The fresh join inside its selected working window
Source: `03-separation.tex:91–112,1065–1116,1335–1392`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.ChildIsolation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

open private isolationTransition_prefix_mem_atoms isolation_child_label_eq_castSucc isolationFormulaEvaluation
  isolation_readyFilter_of_atTop isolation_list_mapped_sum_le isolation_absent_collar_norm isolationTransition_child_mem_atoms
  from Hilbert16.CleanRoom.Calculus.NumberIsolationRate
open private piece_difference_isolation from Hilbert16.CleanRoom.Calculus.NumberNewJoinError

theorem child_isolation_estimate_on_workingCut {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (epsilon : S'.geometry.epsilon p ≤ ε)
    {shift : ℝ}
    (hrel : P.source.Successor shift S')
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a), R''.backstep + (U c hc).lead ≤ shift)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q)
        (childIsolationFormula C sign p ell a) ((S'.family.test q).admittedRegion S'.bounds.threshold sign p .collar))
      (K c : ℝ), 0 < K ∧ 0 < c ∧ c = isolationRate a (S'.geometry.epsilon p) δ κ ∧
      ∀ᶠ x in readyFilter S'.family,
        (∀ child (hc : child ∈ earlierChildSet C p ell a),
          (U child hc).far.Ready (S'.family.test x.1).path x.2) →
        S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
        (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
          ‖(evaluation x.1 sign).jet [] z‖ ≤
            K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2) := by
  have hzeroParent : [] ∈ P.request.derivatives := P.coupling.control.zeroth
  have hzeroChild : [] ∈ (childRequestAt C P.request p ell a requestAngle requestAnglePos).derivatives := by
    simpa [childRequestAt] using hzeroParent
  rcases hrefines with
    ⟨hlabels, _, hderivatives, _, _, _, htransitions, _, _, hTaylor, _, _, _⟩
  have hzeroth : [] ∈ R''.derivatives := hderivatives hzeroChild
  let α := prefixCoefficients ell p
  let budget : ℝ := childBudget a
  let next : Fin m := ⟨p.val + 1, hp⟩
  have hspec : ∀ sign,
      (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈ R''.transitions := by
    intro sign
    apply htransitions
    have hmem : (⟨sign, p, α, budget⟩ : TransitionRequest m) ∈
        (childRequestAt C P.request p ell a requestAngle requestAnglePos).transitions := by
      dsimp [childRequestAt, budget, α]
      cases sign <;> simp
    exact hmem
  have hselectedLabel : ∀ sign,
      (sign, PacketLabel.child p α a) ∈ R''.labels := by
    intro sign
    apply hlabels
    have hmem : (sign, PacketLabel.child p α a) ∈
        (childRequestAt C P.request p ell a requestAngle requestAnglePos).labels := by
      dsimp [childRequestAt, α]
      cases sign <;> simp
    exact hmem
  have hlmem : ∀ (sign : Bool) (t : ℝ),
      t ∈ C.tree.children sign p α → a < t →
      t < max 0 budget + 1 →
      (sign, PacketLabel.child p α t) ∈ laterChildLabels C p ell a sign := by
    intro sign t hchild hat hcut
    refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hat⟩
    exact (Set.Finite.mem_toFinset (C.tree.children_left_finite sign p α
      (max 0 budget + 1))).mpr ⟨hchild, Set.mem_Iic.mpr hcut.le⟩
  have hrequestLaterLabel : ∀ (sign : Bool) (t : ℝ),
      t ∈ C.tree.children sign p α → a < t → t < max 0 budget + 1 →
      (sign, PacketLabel.child p α t) ∈ R''.labels := by
    intro sign t hchild hat hcut
    apply hlabels
    have hmem : (sign, PacketLabel.child p α t) ∈
        (childRequestAt C P.request p ell a requestAngle requestAnglePos).labels := by
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      cases sign with
      | true => exact Finset.mem_union.mpr (Or.inl (hlmem true t hchild hat hcut))
      | false => exact Finset.mem_union.mpr (Or.inr (hlmem false t hchild hat hcut))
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
  have hεfixed : ∀ q, εlow ≤ (S'.family.test q).geometry.epsilon p := by
    intro q
    change S'.geometry.epsilon p ≤ (S'.family.test q).geometry.epsilon p
    rw [S'.geometry.epsilon_fixed q p]
  -- the common bounds are read where they are ready: the ready filter restricted to those points
  obtain ⟨KLater, hKLater, hLater₀⟩ :=
    uniform_later_child_terms_decay_at S'.bounds
      (lf := readyFilter S'.family ⊓
        𝓟 {x | S'.bounds.threshold.Ready (S'.family.test x.1).path x.2}) inf_le_left
      (mem_inf_of_right (mem_principal_self _)) (ell := ell) hp a hzeroth hεlow hεfixed δ hδ
  have hLater := Filter.eventually_inf_principal.mp hLater₀
  let cLater : ℝ := εlow * δ / 16
  have hcLater : 0 < cLater := div_pos (mul_pos hεlow hδ) (by norm_num)
  have horder : 2 ≤ R''.taylorOrder :=
    (le_max_right P.request.taylorOrder 2).trans hTaylor
  obtain ⟨KEarlier, hKEarlier, hEarlier⟩ :=
    earlier_child_terms_decay_atWorkingCut P a hp U ε hε hsmall S' epsilon horder
      hrel advance κ hκ hκU
  let cEarlier : ℝ := κ
  have hcEarlier : 0 < cEarlier := hκ
  let cTail : Bool → ℝ := fun sign =>
    (budget - a) * (Real.exp (-((1 : ℝ) / 100)) * εlow / 2)
  let cChild : ℝ := min cLater cEarlier
  let precision : ℝ := min (min (cTail true) (cTail false)) cChild
  let Kchild : ℝ := max KLater KEarlier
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
  have hKchild0 : 0 ≤ Kchild := le_trans hKLater.le (le_max_left _ _)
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
  filter_upwards [hLater, hEarlier, herrEvent] with x huLater₀ huEarlier₀ huErr
  intro earlierReady huReady hwStart sign z hz hre
  have huLater := huLater₀ huReady
  have huEarlier child hc := huEarlier₀ child hc (earlierReady child hc)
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
  have hprecLater : precision ≤ cLater :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_left cLater cEarlier)
  have hprecEarlier : precision ≤ cEarlier :=
    (min_le_right (min (cTail true) (cTail false)) cChild).trans (min_le_right cLater cEarlier)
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
    obtain ⟨hchild, hcut⟩ := ((Tr sign).truncation.exact_terms t).mp htFin
    have hchild' : t ∈ C.tree.children sign p α := by
      simpa [Tr, α] using hchild
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have hset : t ∈ earlierChildSet C p ell a := by
        change (t ∈ C.tree.children true p α ∨ t ∈ C.tree.children false p α) ∧ t < a
        refine ⟨?_, hlt⟩
        cases sign
        · exact Or.inr hchild'
        · exact Or.inl hchild'
      have hdom : z ∈ Ev.domain sign (PacketLabel.child p α t) := by
        have hzF := BandRoom.collar_subset_fringe (G.room sign p) hz
        have hatom : PacketAtom.raw sign (PacketLabel.child p α t) ∈
            (PacketFormula.transition (C := C) sign p α terms).atoms :=
          isolationTransition_child_mem_atoms sign p α terms htList
        have hmem := ((Tr sign).evaluation x.1).atom_domains _ hatom ⟨hzF, hw⟩
        simpa [PacketAtom.domain] using hmem
      have hraw := huEarlier t hset sign z hz hre hdom
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (G.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KEarlier * Real.exp (-cEarlier * J) := by
        simpa [J, hre, cEarlier] using hraw
      have hdec : Real.exp (-cEarlier * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cEarlier * J = -(cEarlier * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecEarlier hJ0)
      refine hrawJ.trans ?_
      calc
        KEarlier * Real.exp (-cEarlier * J) ≤ Kchild * Real.exp (-cEarlier * J) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
    · exact absurd heq htne
    · have hcutoff := (Tr sign).truncation_terms t htFin
      have hlabel := hrequestLaterLabel sign t hchild' hgt hcutoff
      have hraw := huLater hwStart sign t (hδtree sign t hchild' hgt hcutoff) hlabel z hz hre
      have hrawJ : ‖Complex.exp (((a - t : ℝ) : ℂ) *
            (G.determination sign p).scale p z) *
          (Ev.raw sign (PacketLabel.child p α t)).jet [] z‖ ≤
          KLater * Real.exp (-cLater * J) := by
        simpa [J, hre, cLater] using hraw
      have hdec : Real.exp (-cLater * J) ≤ Real.exp (-precision * J) :=
        Real.exp_le_exp.mpr <| by
          have hL : -cLater * J = -(cLater * J) := by ring
          have hR : -precision * J = -(precision * J) := by ring
          rw [hL, hR]
          exact neg_le_neg (mul_le_mul_of_nonneg_right hprecLater hJ0)
      refine hrawJ.trans ?_
      calc
        KLater * Real.exp (-cLater * J) ≤ Kchild * Real.exp (-cLater * J) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Kchild * Real.exp (-precision * J) :=
          mul_le_mul_of_nonneg_left hdec hKchild0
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

theorem exists_new_join_error_atWorkingCut {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : TerminalWorkingPrefix D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : WorkingEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (hrefines : (childRequestAt C P.request p ell a requestAngle requestAnglePos).Refines R'')
    (epsilon : S'.geometry.epsilon p ≤ ε)
    {upgradeClock : ℝ}
    (earlierClock : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      ClockValuesAtMost (U c hc).far upgradeClock)
    {vNew vOwn : ℝ} (newClock : ClockValuesAtMost S'.bounds.threshold vNew)
    (ownClock : ClockValuesAtMost S'.family.threshold vOwn)
    {shift : ℝ}
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (advance : ∀ c (hc : c ∈ earlierChildSet C p ell a), R''.backstep + (U c hc).lead ≤ shift)
    (δ : ℝ) (hδ : 0 < δ)
    (hδtree : ∀ sign t, t ∈ C.tree.children sign p (prefixCoefficients ell p) → a < t →
      t < max 0 (childBudget a) + 1 → a + δ ≤ t)
    (κ : ℝ) (hκ : 0 < κ)
    (hκU : ∀ c (hc : c ∈ earlierChildSet C p ell a), κ ≤ (5 / 8) * (U c hc).precision) :
    ∃ H₀ : RateThreshold m, familyGate S'.family H₀ ∧
      ClockValuesAtMost H₀ (max (max vOwn vNew) upgradeClock) ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      c = isolationRate a (S'.geometry.epsilon p) δ κ ∧
      ∀ H : RateThreshold m, ThresholdAbove S'.family H H₀ →
      ∀ q sign (piece : ∀ j : Fin m, j ≤ ⟨p.val + 1, hp⟩ → FormulaEvaluation (S'.evaluation q)
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
          (((S'.family.test q).geometry.room sign j).domain ∩
            (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) (z : ℂ),
        z ∈ ((S'.family.test q).geometry.room sign p).collar →
        (S'.family.test q).InWindow H z.re →
        ‖(piece p (by change p.val ≤ p.val + 1; omega)).jet [] z -
            (piece ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  classical
  obtain ⟨isoEval, K, c, hK, hc, hceq, hiso⟩ :=
    child_isolation_estimate_on_workingCut P a hp U ε hε hsmall S' requestAnglePos hrefines
      epsilon hrel advance δ hδ hδtree κ hκ hκU
  let bound : ℕ × ℝ → Prop := fun x =>
    (∀ child (hc : child ∈ earlierChildSet C p ell a),
      (U child hc).far.Ready (S'.family.test x.1).path x.2) →
    S'.bounds.threshold.Ready (S'.family.test x.1).path x.2 →
    (S'.family.test x.1).workingAnchor - R''.backstep ≤ x.2 → ∀ sign (z : ℂ),
    z ∈ ((S'.family.test x.1).geometry.room sign p).collar → z.re = x.2 →
      ‖(isoEval x.1 sign).jet [] z‖ ≤
        K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2)
  obtain ⟨H₀, hgate, checkedClock, hbound⟩ :=
    (eventually_readyFilter_iff S'.family bound).mp hiso
  let keys := (earlierChildSet_finite C p ell a).toFinset
  let earlier : RateThreshold m := ⟨keys.attach.toList.flatMap fun t =>
    (U t.1 ((Set.Finite.mem_toFinset _).1 t.2)).far.comparisons⟩
  let joint : RateThreshold m :=
    ⟨H₀.comparisons ++ S'.bounds.threshold.comparisons ++ earlier.comparisons⟩
  have earlierNames : familyGate S'.family earlier := by
    intro e he
    obtain ⟨t, _, inT⟩ := List.mem_flatMap.1 he
    obtain ⟨s, hs, same⟩ := (U t.1 ((Set.Finite.mem_toFinset _).1 t.2)).far_gate e inT
    obtain ⟨s', hs', kept⟩ := hexpr s hs
    exact ⟨s', hs', same.trans kept⟩
  have earlierBound : ClockValuesAtMost earlier upgradeClock := by
    intro e he clock
    obtain ⟨t, _, inT⟩ := List.mem_flatMap.1 he
    exact earlierClock t.1 ((Set.Finite.mem_toFinset _).1 t.2) e inT clock
  refine ⟨joint, gate_append (gate_append hgate S'.bounds.threshold_expressions) earlierNames,
    clockValuesAtMost_append (clockValuesAtMost_append
      (clockValuesAtMost_of_clockWithin ownClock checkedClock) newClock) earlierBound, K, c, hK, hc, hceq, ?_⟩
  intro H hAbove q sign piece z hz hzready
  have hr := hAbove q z.re hzready.2
  have hready : H₀.Ready (S'.family.test q).path z.re :=
    fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
  have hw : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
    ⟨hzready.1, fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))⟩
  have earlierReady (child : ℝ) (hc : child ∈ earlierChildSet C p ell a) :
      (U child hc).far.Ready (S'.family.test q).path z.re := by
    intro e he
    let t : {x // x ∈ keys} := ⟨child, (Set.Finite.mem_toFinset _).2 hc⟩
    exact hr e (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, by simp, he⟩))
  rw [piece_difference_isolation hp sign piece (isoEval q sign) hz hw]
  exact hbound q z.re (commonStart_lt_of_collar hz) hready earlierReady hw.2 hzready.1 sign z hz rfl

#print axioms exists_new_join_error_atWorkingCut

end Hilbert16.CleanRoom
