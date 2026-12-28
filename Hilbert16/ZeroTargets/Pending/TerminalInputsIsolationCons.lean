import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Retest.FormalArray
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The isolation estimate for nonempty words

On the narrowed terminal collar past the first left edge, every requested jet of the child-isolation
formula is bounded by the terminal constant times `exp (-precision · V_p)`.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The isolation estimate of the nonzero requested jets.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem isolation_cons (I : TerminalSourceInputs G a last) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ G.request.derivatives)
    (hcons : word ≠ []) (z : ℂ)
    (hz : z ∈ (I.narrowing.geometry.room sign p).collar) (hzleft : I.leftEdge < z.re) :
    ‖(I.evaluation sign).jet word z‖ ≤
      I.terminalConstant * Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
  classical
  let budget : ℝ := I.budget sign
  have hab : a < budget := I.budget_gt sign
  let t : TransitionRequest m := ⟨sign, p, prefixCoefficients ell p, budget⟩
  have hrequest' : t ∈ G.request.transitions := by
    simpa [t, budget] using I.budget_transition sign
  let Tr := G.coupled.bounds.transition t hrequest'
  have hzold : z ∈ (G.test.geometry.room sign p).collar :=
    terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
  have hzfringe : z ∈ (G.test.geometry.room sign p).fringe :=
    terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hzold
  let left := I.leftEdge
  have hreadyStart : I.left ≤ left := I.left_le_leftEdge
  have herrorStart : I.left ≤ left := hreadyStart
  have hready : ∀ u, I.left ≤ u → G.control.far.threshold.Ready G.test.path u :=
    I.left_ready
  have herror : ∀ u, I.left ≤ u → G.test.geometry.error.value u ≤ 1 / 100 :=
    I.left_error
  have hreadyFar : G.control.far.threshold.Ready G.test.path z.re :=
    hready z.re (hreadyStart.trans hzleft.le)
  have hreadyBounds : G.coupled.bounds.threshold.Ready G.test.path z.re :=
    G.control.far.packet_ready () z.re hreadyFar
  have hw := I.inWindow_of_leftEdge hzleft.le
  have hadmitted : z ∈ G.test.admittedRegion G.coupled.bounds.threshold sign p .fringe :=
    ⟨hzfringe, hw⟩
  have herrorZ : G.test.geometry.error.value z.re ≤ 1 / 100 :=
    herror z.re (herrorStart.trans hzleft.le)
  have hrate : 0 < G.test.path.rate p z.re :=
    G.test.geometry.rates_positive sign p z.re hzold.1.1
  have hwidth := G.test.geometry.collar_width_quarter sign p z.re hzold.1.1
  have hthin := terminalQuarterCollarThin (G.test.path.rate p z.re)
    (G.test.geometry.epsilon p) ((G.test.geometry.room sign p).collarWidth z.re)
    (G.test.geometry.error.value z.re) hrate (G.test.geometry.epsilon_positive p).le
    (G.test.geometry.error.nonnegative z.re) herrorZ hwidth
  have hscaleLower := terminalCollarScale_re_lower G.test.geometry sign p z hzold hthin
  let margin := Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2
  have hRe : margin * G.test.path.joinCost p z.re ≤
      ((G.test.geometry.determination sign p).scale p z).re := by
    simpa [margin, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaleLower
  let marginLower := I.marginLower
  have hmarginLowerLe : marginLower ≤ margin := by
    have hexp : Real.exp (-(1 / 100 : ℝ)) ≤
        Real.exp (-G.test.geometry.error.value z.re) := by
      apply Real.exp_le_exp.mpr
      linarith
    dsimp [marginLower, margin]
    calc
      Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2 =
          Real.exp (-(1 / 100 : ℝ)) * (G.test.geometry.epsilon p / 2) := by ring
      _ ≤ Real.exp (-G.test.geometry.error.value z.re) *
            (G.test.geometry.epsilon p / 2) :=
        mul_le_mul_of_nonneg_right hexp
          (div_nonneg (G.test.geometry.epsilon_positive p).le (by norm_num))
      _ = Real.exp (-G.test.geometry.error.value z.re) *
            G.test.geometry.epsilon p / 2 := by ring
  let boundedChildSet : Bool → Set ℝ := fun s =>
    C.tree.children s p (prefixCoefficients ell p) ∩
      Set.Iio (max 0 (I.budget s) + 1)
  have hboundedChildFinite (s : Bool) : (boundedChildSet s).Finite := by
    simpa [boundedChildSet] using I.boundedChildren_finite s
  let boundedChildren : Bool → Finset ℝ := I.boundedChildren
  let laterChildren : Bool → Finset ℝ := fun s =>
    (boundedChildren s).filter (fun c => decide (a < c))
  let laterGaps : Bool → Finset ℝ := fun s =>
    (laterChildren s).image (fun c => c - a)
  let positiveGaps : Bool → Finset ℝ := I.positiveGaps
  let minimumGap : Bool → ℝ := fun s =>
    (positiveGaps s).min' ⟨I.budget s - a, Finset.mem_insert_self _ _⟩
  let globalGap : ℝ := I.globalGap
  have hminimumGapPositive (s : Bool) : 0 < minimumGap s := by
    change 0 < (positiveGaps s).min' ⟨I.budget s - a, Finset.mem_insert_self _ _⟩
    have hmem := Finset.min'_mem (positiveGaps s)
      ⟨I.budget s - a, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp hmem with heq | hgap
    · rw [heq]
      exact sub_pos.mpr (I.budget_gt s)
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
      rw [← heq]
      exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
  have hglobalGapPositive : 0 < globalGap := by
    change 0 < min (minimumGap true) (minimumGap false)
    exact lt_min (hminimumGapPositive true) (hminimumGapPositive false)
  have hglobalGapLe (s : Bool) : globalGap ≤ minimumGap s := by
    cases s with
    | false =>
        change min
          ((I.positiveGaps true).min' ⟨I.budget true - a, Finset.mem_insert_self _ _⟩)
          ((I.positiveGaps false).min' ⟨I.budget false - a, Finset.mem_insert_self _ _⟩) ≤
          (I.positiveGaps false).min' ⟨I.budget false - a, Finset.mem_insert_self _ _⟩
        exact min_le_right _ _
    | true =>
        change min
          ((I.positiveGaps true).min' ⟨I.budget true - a, Finset.mem_insert_self _ _⟩)
          ((I.positiveGaps false).min' ⟨I.budget false - a, Finset.mem_insert_self _ _⟩) ≤
          (I.positiveGaps true).min' ⟨I.budget true - a, Finset.mem_insert_self _ _⟩
        exact min_le_left _ _
  have hminimumGapBudget : minimumGap sign ≤ budget - a := by
    exact Finset.min'_le (positiveGaps sign) (budget - a)
      (Finset.mem_insert_self _ _)
  have hglobalGapBudget : globalGap ≤ budget - a :=
    (hglobalGapLe sign).trans hminimumGapBudget
  let sourcePrecision := I.sourcePrecision
  have hmarginLowerPositive : 0 < marginLower := by
    change 0 < Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2
    exact div_pos
      (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p)) (by norm_num)
  have hsourceBudgetMargin : sourcePrecision ≤ (budget - a) * margin := by
    have hsourceGap : sourcePrecision ≤ globalGap * marginLower / 2 := by
      change I.sourcePrecision ≤ I.globalGap * I.marginLower / 2
      exact min_le_right _ _
    have hgapNonneg : 0 ≤ budget - a := sub_nonneg.mpr hab.le
    have hglobalMarginNonneg : 0 ≤ globalGap * marginLower :=
      mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le
    calc
      sourcePrecision ≤ globalGap * marginLower / 2 := hsourceGap
      _ ≤ globalGap * marginLower := by
        exact div_le_self hglobalMarginNonneg (by norm_num : (1 : ℝ) ≤ 2)
      _ ≤ (budget - a) * marginLower :=
        mul_le_mul_of_nonneg_right hglobalGapBudget hmarginLowerPositive.le
      _ ≤ (budget - a) * margin :=
        mul_le_mul_of_nonneg_left hmarginLowerLe hgapNonneg
  have hjoinNonneg : 0 ≤ G.test.path.joinCost p z.re :=
    div_nonneg (Real.exp_pos _).le hrate.le
  let compactOrdinary : Bool → Set (ComplexSpace n) := I.compact
  have compactSpec (s : Bool) : IsCompact (compactOrdinary s) ∧
      G.request.ordinary.larger ⊆ compactOrdinary s ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children s p (prefixCoefficients ell p)) →
          c < max 0 (I.budget s) + 1 →
            compactOrdinary s ⊆ (C.coefficient s (Function.update ell p c)).domain := by
    exact ⟨I.compact_isCompact s, I.larger_subset s, I.compact_domain s⟩
  let jetBtrue := I.jetBound
  let jetBfalse := I.jetBound
  have hjetBtrue : 0 ≤ jetBtrue := I.jetBound_nonneg
  have hjetBfalse : 0 ≤ jetBfalse := I.jetBound_nonneg
  let jetBound := max jetBtrue jetBfalse
  have hjetBoundNonneg : 0 ≤ jetBound :=
    le_trans hjetBtrue (le_max_left _ _)
  let childCount := I.childCount
  have hchildCountNonneg : 0 ≤ childCount := by
    change 0 ≤ max ((I.boundedChildren true).card : ℝ)
      ((I.boundedChildren false).card : ℝ)
    positivity
  let childAbsSum : Bool → ℝ := fun s =>
    Finset.sum (boundedChildren s) (fun c => |a - c|)
  let scaleFactor := I.scaleFactor
  have hscaleFactorGe : 1 ≤ scaleFactor := by
    change 1 ≤ max (max 1 |a|) (max (childAbsSum true) (childAbsSum false))
    exact le_trans (le_max_left (1 : ℝ) |a|) (le_max_left _ _)
  let wordInflation := I.wordInflation
  have hwordInflationNonneg : 0 ≤ wordInflation := by
    change 0 ≤ Finset.sum G.request.derivatives
      (fun w => (2 : ℝ) ^ w.length * I.scaleFactor ^ w.length)
    refine Finset.sum_nonneg ?_
    intro w _
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _)
  let jetInflation := wordInflation *
    (G.coupled.bounds.constant + childCount * jetBound)
  have hjetInflationEq : jetInflation = I.jetInflation := by
    change I.wordInflation *
      (G.coupled.bounds.constant + I.childCount * max I.jetBound I.jetBound) =
      I.wordInflation * (G.coupled.bounds.constant + I.childCount * I.jetBound)
    simp
  let terminalConstant := I.terminalConstant
  have hjetLe : jetInflation ≤ terminalConstant := by
    rw [hjetInflationEq]
    change I.jetInflation ≤
      G.coupled.commonBound * Real.exp I.sourceFactor +
        G.coupled.bounds.constant + I.childCount * I.coefficientBound + I.jetInflation + 1
    have hsourceNonneg : 0 ≤ G.coupled.commonBound * Real.exp I.sourceFactor :=
      mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
    have hcoefficientNonneg : 0 ≤ I.childCount * I.coefficientBound :=
      mul_nonneg hchildCountNonneg I.coefficientBound_nonneg
    have htailNonneg : 0 ≤ G.coupled.commonBound * Real.exp I.sourceFactor +
        G.coupled.bounds.constant + I.childCount * I.coefficientBound + 1 := by
      exact add_nonneg
        (add_nonneg
          (add_nonneg hsourceNonneg G.coupled.bounds.constant_positive.le)
          hcoefficientNonneg)
        (by norm_num : (0 : ℝ) ≤ 1)
    calc
      I.jetInflation ≤ I.jetInflation +
          (G.coupled.commonBound * Real.exp I.sourceFactor +
            G.coupled.bounds.constant + I.childCount * I.coefficientBound + 1) :=
        le_add_of_nonneg_right htailNonneg
      _ = G.coupled.commonBound * Real.exp I.sourceFactor +
          G.coupled.bounds.constant + I.childCount * I.coefficientBound + I.jetInflation + 1 := by
        ring
  let hEval := I.evaluation
  let lastFree : Fin k := I.lastFree
  have hlastFree : F.freeNode lastFree = p := I.last_free
  let hearlier := I.earlier_room
  have hjetBtrueBound : ∀ c, c ∈ boundedChildren true → ∀ q ∈ G.request.derivatives,
      ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ compactOrdinary true →
        ‖complexIndependentJet q
          (fun y => (C.coefficient true (Function.update ell p c)).value
            (terminalOrdinaryProjection y)) x‖ ≤ jetBtrue := by
    intro c hc q hq x hx
    have hcset := (I.boundedChildren_finite true).mem_toFinset.mp hc
    change c ∈ C.tree.children true p (prefixCoefficients ell p) ∧
      c < max 0 (I.budget true) + 1 at hcset
    exact I.jet_bound true c hcset.1 hcset.2 q hq x (by simpa [compactOrdinary] using hx)
  have hjetBfalseBound : ∀ c, c ∈ boundedChildren false → ∀ q ∈ G.request.derivatives,
      ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ compactOrdinary false →
        ‖complexIndependentJet q
          (fun y => (C.coefficient false (Function.update ell p c)).value
            (terminalOrdinaryProjection y)) x‖ ≤ jetBfalse := by
    intro c hc q hq x hx
    have hcset := (I.boundedChildren_finite false).mem_toFinset.mp hc
    change c ∈ C.tree.children false p (prefixCoefficients ell p) ∧
      c < max 0 (I.budget false) + 1 at hcset
    exact I.jet_bound false c hcset.1 hcset.2 q hq x (by simpa [compactOrdinary] using hx)
  have hwordSub : ∀ q, q.Sublist word → q ∈ G.request.derivatives :=
    fun q hq => G.request.derivatives_sublist word hword q hq
  let terms := Tr.truncation.terms.toList
  let remTerms := terms.filter (· ≠ a)
  have htermsNodup : terms.Nodup := by
    simpa [terms] using Finset.nodup_toList Tr.truncation.terms
  obtain ⟨WS, vS, hWS, hxWS, hatomsS, _, hjetS⟩ := (hEval sign).local_formula z ⟨hz, hw⟩
  obtain ⟨WU, vU, hWU, hxWU, hatomsU, _, hjetU⟩ :=
    (Tr.evaluation ()).local_formula z hadmitted
  have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixAtomIso : PacketAtom.raw (C := C) sign
      ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hselectedAtom : PacketAtom.raw (C := C) sign
      (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixAtomTr : PacketAtom.raw (C := C) sign
      ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms := by
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.sum]
  obtain ⟨U0, hU0, hxU0, hU0sub, hcoord⟩ := terminalLogReading_coordinate_subset z sign p
    lastFree hlastFree WS vS hWS hxWS hatomsS hlogAtom hzold.1
  let U := U0 ∩ WU
  have hU : IsOpen U := hU0.inter hWU
  have hxU : G.test.input z ∈ U := ⟨hxU0, hxWU⟩
  have hUWS : U ⊆ WS := fun x hx => hU0sub hx.1
  have hUWU : U ⊆ WU := fun x hx => hx.2
  let coordFun : ComplexSpace (n + k) → ℂ := fun x => x (Fin.natAdd n lastFree)
  let coordIndex : Fin (n + k) := Fin.natAdd n lastFree
  have hcoordU : ∀ x ∈ U, Complex.exp (vS (.logarithm sign p p) x) = coordFun x :=
    fun x hx => hcoord hx.1
  let Z : ℂ := (G.test.geometry.determination sign p).scale p z
  have hcoordZ : coordFun (G.test.input z) = Z := by
    have hdetDomain := G.test.geometry.domain_inside sign p hzold.1
    have hfree := (G.test.geometry.determination sign p).free_identity z hdetDomain lastFree
    have hfreeP : (G.test.geometry.determination sign p).logarithm p z =
        G.test.path.freeLog z lastFree := by simpa only [hlastFree] using hfree
    have hscale : Z = Complex.exp (G.test.path.freeLog z lastFree) := by
      simp [Z, BandDetermination.scale, hfreeP]
    have happend : coordFun (G.test.input z) =
        Complex.exp (G.test.path.freeLog z lastFree) := by
      simp [coordFun, PacketTest.input]
    exact happend.trans hscale.symm
  have hoverlap : ∀ atom, atom ∈ (childIsolationFormula C sign p ell a).atoms →
      atom ∈ (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms →
      Set.EqOn (vS atom) (vU atom) (WS ∩ WU) := by
    intro atom h1 h2 x hx
    obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hatomsS atom h1
    obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hatomsU atom h2
    have hsame := atom.function.overlap r₁ r₂ (htag₁.trans htag₂.symm)
      ⟨hdom₁ hx.1, hdom₂ hx.2⟩
    calc
      vS atom x = atom.function.value r₁ x := heq₁ hx.1
      _ = atom.function.value r₂ x := hsame
      _ = vU atom x := (heq₂ hx.2).symm
  have hatomSmooth (atom : PacketAtom C)
      (hatom : atom ∈
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).atoms) :
      ContDiffOn ℝ (⊤ : ℕ∞) (vU atom) U := by
    obtain ⟨r, _, hdom, heq⟩ := hatomsU atom hatom
    exact terminalReading_contDiffOn (fun x hx => hdom (hUWU hx))
      (fun x hx => heq (hUWU hx))
  have hprefixEq : ∀ x ∈ U,
      vS (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x =
        vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x := by
    intro x hx
    exact hoverlap _ hprefixAtomIso hprefixAtomTr ⟨hUWS hx, hUWU hx⟩
  have hlogTerm : ∀ x ∈ U, ∀ t ∈ terms,
      Complex.exp (vU (.logarithm sign p p) x) = coordFun x := by
    intro x hx t ht
    have hlogTr := terminalTransition_log_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms ht
    have heq := hoverlap _ hlogAtom hlogTr ⟨hUWS hx, hUWU hx⟩
    rw [← heq]
    exact hcoordU x hx
  have hselectedEq : ∀ x ∈ U, a ∈ terms →
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x =
        vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
    intro x hx ha
    have hchildTr := terminalTransition_child_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms ha
    exact hoverlap _ hselectedAtom hchildTr ⟨hUWS hx, hUWU hx⟩
  have hselectedZero : a ∉ terms → ∀ x ∈ U,
      vS (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x = 0 := by
    intro ha x hx
    have hcutoff : a < Tr.truncation.cutoff := hab.trans Tr.truncation.deeper
    have haNotChild : a ∉ C.tree.children sign p (prefixCoefficients ell p) := by
      intro haChild
      have haFin : a ∈ Tr.truncation.terms :=
        (Tr.truncation.exact_terms a).2 ⟨haChild, hcutoff⟩
      exact ha (by simpa [terms] using Finset.mem_toList.mpr haFin)
    obtain ⟨r, _, hdom, heq⟩ := hatomsS
      (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) hselectedAtom
    exact (heq (hUWS hx)).trans (C.absent_raw sign p (prefixCoefficients ell p) a
      haNotChild r x (hdom (hUWS hx)))
  have hpoint : ∀ x ∈ U,
      (childIsolationFormula C sign p ell a).eval vS x =
        Complex.exp ((a : ℂ) * coordFun x) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU x +
          (remTerms.map fun (t : ℝ) =>
            Complex.exp (((a - t : ℝ) : ℂ) * coordFun x) *
              vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
    intro x hx
    exact terminalIsolation_scaled_transition_identity vS vU sign p ell a terms htermsNodup
      x (coordFun x) (hcoordU x hx) (fun t ht => hlogTerm x hx t ht) (hprefixEq x hx)
      (fun ha => hselectedEq x hx ha) (fun ha => hselectedZero ha x hx)
  let trFun : ComplexSpace (n + k) → ℂ :=
    (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval vU
  have htrSmooth : ContDiffOn ℝ (⊤ : ℕ∞) trFun U := by
    let closedFun : ComplexSpace (n + k) → ℂ := fun x =>
      vU (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
            vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum
    have hprefixSmooth := hatomSmooth _ hprefixAtomTr
    have htermSmooth : ∀ t ∈ terms, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
          vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x) U := by
      intro t ht
      have hlogSmooth := hatomSmooth _
        (terminalTransition_log_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms ht)
      have hchildSmooth := hatomSmooth _
        (terminalTransition_child_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms ht)
      exact (((contDiffOn_const.mul hlogSmooth.cexp).cexp).mul hchildSmooth)
    have hsumSmooth := terminalSmooth_listSum terms
      (fun t x => Complex.exp ((-(t : ℂ)) * Complex.exp (vU (.logarithm sign p p) x)) *
        vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x)
      U htermSmooth
    have hclosedSmooth : ContDiffOn ℝ (⊤ : ℕ∞) closedFun U := by
      simpa [closedFun] using hprefixSmooth.sub hsumSmooth
    exact hclosedSmooth.congr fun x _ => by
      simpa [trFun, closedFun] using
        terminalTransition_eval vU sign p (prefixCoefficients ell p) terms x
  let scaledFun : ComplexSpace (n + k) → ℂ :=
    fun x => Complex.exp ((a : ℂ) * coordFun x) * trFun x
  have hscaledSmooth : ContDiffOn ℝ (⊤ : ℕ∞) scaledFun U :=
    (terminalExpCoord_contDiff coordIndex (a : ℂ)).contDiffOn.mul htrSmooth
  let gapFun : ℝ → ComplexSpace (n + k) → ℂ := fun t x =>
    Complex.exp (((a - t : ℝ) : ℂ) * coordFun x) *
      vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  have hgapSmooth : ∀ t ∈ remTerms, ContDiffOn ℝ (⊤ : ℕ∞) (gapFun t) U := by
    intro t ht
    have htTerms : t ∈ terms := (List.mem_filter.mp ht).1
    exact (terminalExpCoord_contDiff coordIndex (((a - t : ℝ) : ℂ))).contDiffOn.mul
      (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
        (prefixCoefficients ell p) terms htTerms))
  let remFun : ComplexSpace (n + k) → ℂ :=
    fun x => (remTerms.map fun (t : ℝ) => gapFun t x).sum
  have hremSmooth : ContDiffOn ℝ (⊤ : ℕ∞) remFun U := by
    simpa [remFun] using terminalSmooth_listSum remTerms gapFun U hgapSmooth
  let isoFun : ComplexSpace (n + k) → ℂ :=
    (childIsolationFormula C sign p ell a).eval vS
  have hisoPoint : ∀ x ∈ U, isoFun x = scaledFun x + remFun x := by
    intro x hx
    simpa [isoFun, scaledFun, remFun, gapFun, trFun] using hpoint x hx
  have hjetSum : (hEval sign).jet word z =
      complexIndependentJet word scaledFun (G.test.input z) +
        complexIndependentJet word remFun (G.test.input z) := by
    rw [hjetS word, terminalIndependentJet_eqOn_open hU hisoPoint word hxU,
      terminalIndependentJet_add hU hscaledSmooth hremSmooth word hxU]
  let wordFactor : ℝ := (2 : ℝ) ^ word.length * scaleFactor ^ word.length
  have hwordFactorNonneg : 0 ≤ wordFactor := by
    dsimp [wordFactor]
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _)
  have hwordFactorLe : wordFactor ≤ wordInflation := by
    have hsingle := Finset.single_le_sum
      (f := fun w => (2 : ℝ) ^ w.length * scaleFactor ^ w.length)
      (fun w _ => mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscaleFactorGe) _))
      hword
    change (2 : ℝ) ^ word.length * scaleFactor ^ word.length ≤
      Finset.sum G.request.derivatives
        (fun w => (2 : ℝ) ^ w.length * scaleFactor ^ w.length)
    exact hsingle
  have htrSub : ∀ q, q.Sublist word →
      ‖complexIndependentJet q trFun (G.test.input z)‖ ≤
        G.coupled.bounds.constant * Real.exp (-budget * Z.re) := by
    intro q hq
    rw [show complexIndependentJet q trFun (G.test.input z) =
      (Tr.evaluation ()).jet q z from (hjetU q).symm]
    exact Tr.estimate () q (hwordSub q hq) z hadmitted
  have hfScaled : ∀ q, q.Sublist word →
      ‖complexIndependentJet q (fun y => Complex.exp ((a : ℂ) * coordFun y))
        (G.test.input z)‖ ≤
        max 1 ‖(a : ℂ)‖ ^ word.length * Real.exp (a * Z.re) := by
    intro q hq
    have hsub := terminalExpSubword_norm_le coordIndex (a : ℂ) word q hq
      (G.test.input z)
    have hfun : (fun y => Complex.exp ((a : ℂ) * y coordIndex)) =
        (fun y => Complex.exp ((a : ℂ) * coordFun y)) := by
      funext y
      simp [coordFun, coordIndex]
    have hre : (((a : ℂ) * (G.test.input z) coordIndex).re) = a * Z.re := by
      rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
        simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
    simpa [hfun, hre] using hsub
  have hnormA : ‖(a : ℂ)‖ = |a| := by simp
  have hbaseA : max 1 ‖(a : ℂ)‖ ^ word.length ≤ scaleFactor ^ word.length := by
    rw [hnormA]
    change (max 1 |a|) ^ word.length ≤
      (max (max 1 |a|) (max (childAbsSum true) (childAbsSum false))) ^ word.length
    exact pow_le_pow_left₀
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) |a|))
      (le_max_left (max (1 : ℝ) |a|) (max (childAbsSum true) (childAbsSum false)))
      word.length
  have htransDecay : Real.exp (a * Z.re) * Real.exp (-budget * Z.re) ≤
      Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    have hcoef : a - budget ≤ 0 := by linarith
    have hRe' : (a - budget) * Z.re ≤
        (a - budget) * (margin * G.test.path.joinCost p z.re) :=
      mul_le_mul_of_nonpos_left hRe hcoef
    have hcmp : sourcePrecision * G.test.path.joinCost p z.re ≤
        (budget - a) * margin * G.test.path.joinCost p z.re := by
      calc
        sourcePrecision * G.test.path.joinCost p z.re ≤
            ((budget - a) * margin) * G.test.path.joinCost p z.re :=
          mul_le_mul_of_nonneg_right hsourceBudgetMargin hjoinNonneg
        _ = (budget - a) * margin * G.test.path.joinCost p z.re := by ring
    calc
      Real.exp (a * Z.re) * Real.exp (-budget * Z.re) =
          Real.exp ((a - budget) * Z.re) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((a - budget) * (margin * G.test.path.joinCost p z.re)) :=
        Real.exp_le_exp.mpr hRe'
      _ ≤ Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        apply Real.exp_le_exp.mpr
        have hneg : (a - budget) * (margin * G.test.path.joinCost p z.re) =
            -((budget - a) * margin * G.test.path.joinCost p z.re) := by ring
        linarith
  have hscaledNorm : ‖complexIndependentJet word scaledFun (G.test.input z)‖ ≤
      wordInflation * G.coupled.bounds.constant *
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    have hmul := terminalMulJet_norm_le hU
      (terminalExpCoord_contDiff coordIndex (a : ℂ)).contDiffOn htrSmooth word hxU
      hfScaled htrSub
    have hprefactor : (2 : ℝ) ^ word.length *
        (max 1 ‖(a : ℂ)‖ ^ word.length) * G.coupled.bounds.constant ≤
        wordInflation * G.coupled.bounds.constant := by
      apply mul_le_mul_of_nonneg_right _ G.coupled.bounds.constant_positive.le
      calc
        (2 : ℝ) ^ word.length * (max 1 ‖(a : ℂ)‖ ^ word.length) ≤
            (2 : ℝ) ^ word.length * scaleFactor ^ word.length :=
          mul_le_mul_of_nonneg_left hbaseA (pow_nonneg (by norm_num) _)
        _ = wordFactor := by simp [wordFactor]
        _ ≤ wordInflation := hwordFactorLe
    calc
      ‖complexIndependentJet word scaledFun (G.test.input z)‖ ≤
          (2 : ℝ) ^ word.length *
            (max 1 ‖(a : ℂ)‖ ^ word.length * Real.exp (a * Z.re)) *
            (G.coupled.bounds.constant * Real.exp (-budget * Z.re)) := by
        simpa [scaledFun] using hmul
      _ = ((2 : ℝ) ^ word.length * (max 1 ‖(a : ℂ)‖ ^ word.length) *
            G.coupled.bounds.constant) *
          (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) := by ring
      _ ≤ (wordInflation * G.coupled.bounds.constant) *
          (Real.exp (a * Z.re) * Real.exp (-budget * Z.re)) :=
        mul_le_mul_of_nonneg_right hprefactor
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ ≤ (wordInflation * G.coupled.bounds.constant) *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
        mul_le_mul_of_nonneg_left htransDecay
          (mul_nonneg hwordInflationNonneg G.coupled.bounds.constant_positive.le)
      _ = wordInflation * G.coupled.bounds.constant *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
  have hchildData (c : ℝ) (hc : c ∈ terms) :
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
        c < max 0 budget + 1 ∧ c ∈ boundedChildren sign := by
    have hcFin : c ∈ Tr.truncation.terms :=
      Finset.mem_toList.mp (by simpa [terms] using hc)
    have hExact := (Tr.truncation.exact_terms c).mp hcFin
    have hBudget : c < max 0 budget + 1 := by simpa [t, budget] using Tr.truncation_terms c hcFin
    have hset : c ∈ boundedChildSet sign := ⟨hExact.1, hBudget⟩
    exact ⟨hExact.1, hBudget, (hboundedChildFinite sign).mem_toFinset.mpr hset⟩
  have hcoeffRoom (c : ℝ) (hc : c ∈ terms) :
      G.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p c)).domain := by
    obtain ⟨hcChild, hcBudget, _⟩ := hchildData c hc
    exact (compactSpec sign).2.1.trans
      ((compactSpec sign).2.2 c (Or.inr hcChild) hcBudget)
  have hordinaryRange := G.test.room_ordinary_range hzold.1
  have hinputProj : terminalOrdinaryProjection (G.test.input z) =
      G.test.ordinary.value z := by
    rw [terminalOrdinaryProjection_coordinates]
    funext j
    simp [PacketTest.input]
  have hinputLarger : terminalOrdinaryProjection (G.test.input z) ∈
      G.request.ordinary.larger := by
    rw [hinputProj]
    exact hordinaryRange.2
  have hprojCompact : terminalOrdinaryProjection (G.test.input z) ∈
      compactOrdinary sign := (compactSpec sign).2.1 hinputLarger
  have hpreOpen : IsOpen (terminalOrdinaryProjection ⁻¹' G.request.ordinary.larger) :=
    G.request.ordinary.larger_open.preimage
      (terminalOrdinaryProjectionRCLM n k).continuous
  have hzChild (c : ℝ) (hc : c ∈ terms) : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) c) :=
    (Tr.evaluation ()).atom_domains
      (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))
      (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc)
      hadmitted
  have hchildJetLe (c : ℝ) (hc : c ∈ terms) (q : List (ComplexDerivativeSlot (n + k)))
      (hq : q.Sublist word) :
      ‖complexIndependentJet q
        (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
        (G.test.input z)‖ ≤ jetBound := by
    obtain ⟨_, _, hcB⟩ := hchildData c hc
    have hread := terminalAtomReading_jet (Tr.evaluation ()) hadmitted hWU hxWU hatomsU
      (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc) q
    rw [hread]
    have hrawJet :
        (PacketAtom.evaluation (G.evaluation ())
          (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))).jet q z =
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).jet q z := rfl
    rw [hrawJet, terminalRawJet_eq_coefficientJet G sign c last hzold.1 (hzChild c hc)
      (hcoeffRoom c hc) q]
    cases sign with
    | true =>
        exact (hjetBtrueBound c hcB q (hwordSub q hq) _ hprojCompact).trans (le_max_left _ _)
    | false =>
        exact (hjetBfalseBound c hcB q (hwordSub q hq) _ hprojCompact).trans (le_max_right _ _)
  have hchildScale (c : ℝ) (hc : c ∈ boundedChildren sign) :
      max 1 |a - c| ≤ scaleFactor := by
    have habs : |a - c| ≤ childAbsSum sign := by
      dsimp [childAbsSum]
      exact Finset.single_le_sum (f := fun c => |a - c|)
        (fun _ _ => abs_nonneg _) hc
    have hsum : childAbsSum sign ≤ max (childAbsSum true) (childAbsSum false) := by
      cases sign with
      | false => exact le_max_right _ _
      | true => exact le_max_left _ _
    exact max_le hscaleFactorGe (habs.trans (hsum.trans (by
      dsimp [scaleFactor]; exact le_max_right _ _)))
  have hchildJetZero (c : ℝ) (hc : c ∈ terms) (hlt : c < a)
      (q : List (ComplexDerivativeSlot (n + k))) :
      complexIndependentJet q
        (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
        (G.test.input z) = 0 := by
    obtain ⟨hcChild, _, _⟩ := hchildData c hc
    have hEarlier : c ∈ earlierChildSet C p ell a := by
      change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
        c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a
      cases sign with
      | false => exact ⟨Or.inr hcChild, hlt⟩
      | true => exact ⟨Or.inl hcChild, hlt⟩
    have hread := terminalAtomReading_jet (Tr.evaluation ()) hadmitted hWU hxWU hatomsU
      (terminalTransition_child_atom_mem (C := C) sign p (prefixCoefficients ell p) terms hc) q
    rw [hread]
    have hrawJet :
        (PacketAtom.evaluation (G.evaluation ())
          (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c))).jet q z =
          ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) c)).jet q z := rfl
    rw [hrawJet, terminalRawJet_eq_coefficientJet G sign c last hzold.1 (hzChild c hc)
      (hcoeffRoom c hc) q]
    exact terminalIndependentJet_eq_zero_of_eqOn hpreOpen
      (fun y hy => hearlier c hEarlier sign (terminalOrdinaryProjection y) hy) q hinputLarger
  have hdecay (c : ℝ) (hc : c ∈ remTerms) (hca : a < c) :
      Real.exp ((a - c) * Z.re) ≤
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
    obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
    have hLater : c ∈ laterChildren sign :=
      Finset.mem_filter.mpr ⟨hcBounded, by simp [hca]⟩
    have hGap : c - a ∈ laterGaps sign := Finset.mem_image.mpr ⟨c, hLater, rfl⟩
    have hglobal : globalGap ≤ c - a :=
      (hglobalGapLe sign).trans (Finset.min'_le (positiveGaps sign) (c - a)
        (Finset.mem_insert_of_mem hGap))
    have hδ : sourcePrecision ≤ (c - a) * margin := by
      calc
        sourcePrecision ≤ globalGap * marginLower / 2 := by
          dsimp [sourcePrecision]; exact min_le_right _ _
        _ ≤ globalGap * marginLower :=
          div_le_self (mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le)
            (by norm_num : (1 : ℝ) ≤ 2)
        _ ≤ (c - a) * marginLower :=
          mul_le_mul_of_nonneg_right hglobal hmarginLowerPositive.le
        _ ≤ (c - a) * margin :=
          mul_le_mul_of_nonneg_left hmarginLowerLe (sub_nonneg.mpr hca.le)
    have hbound := terminalExponentGap_bound (gap := c - a) (margin := margin)
      (join := G.test.path.joinCost p z.re) (δ := sourcePrecision) (Z := Z)
      (sub_pos.mpr hca) hjoinNonneg hRe hδ
    have hnorm : ‖Complex.exp (((-(c - a) : ℝ) : ℂ) * Z)‖ =
        Real.exp (-(c - a) * Z.re) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul]
    calc
      Real.exp ((a - c) * Z.re) = Real.exp (-(c - a) * Z.re) := by congr 1; ring
      _ = ‖Complex.exp (((-(c - a) : ℝ) : ℂ) * Z)‖ := hnorm.symm
      _ ≤ Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := hbound
  have hgapNorm : ∀ c ∈ remTerms,
      ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤
        wordFactor * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    intro c hc
    have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
    obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
    by_cases hca : a < c
    · have hnormC : ‖((a - c : ℝ) : ℂ)‖ = |a - c| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hfC : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y))
            (G.test.input z)‖ ≤
            max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
              Real.exp ((a - c) * Z.re) := by
        intro q hq
        have hsub := terminalExpSubword_norm_le coordIndex (((a - c : ℝ) : ℂ))
          word q hq (G.test.input z)
        have hfun : (fun y => Complex.exp (((a - c : ℝ) : ℂ) * y coordIndex)) =
            (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y)) := by
          funext y
          simp [coordFun, coordIndex]
        have hre : ((((a - c : ℝ) : ℂ) * (G.test.input z) coordIndex).re) =
            (a - c) * Z.re := by
          rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
            simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
        rw [hfun, hre] at hsub
        exact hsub
      have hgC : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z)‖ ≤ jetBound :=
        fun q hq => hchildJetLe c hcTerms q hq
      have hmul := terminalMulJet_norm_le hU
        (terminalExpCoord_contDiff coordIndex (((a - c : ℝ) : ℂ))).contDiffOn
        (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms hcTerms)) word hxU hfC hgC
      have hpow : max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length ≤
          scaleFactor ^ word.length := by
        rw [hnormC]
        exact pow_le_pow_left₀
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 |a - c|))
          (hchildScale c hcBounded) word.length
      calc
        ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤
            (2 : ℝ) ^ word.length *
              (max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
                Real.exp ((a - c) * Z.re)) * jetBound := by
          simpa [gapFun] using hmul
        _ ≤ (2 : ℝ) ^ word.length * (scaleFactor ^ word.length *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) *
            jetBound := by
          apply mul_le_mul_of_nonneg_right _ hjetBoundNonneg
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
          exact mul_le_mul hpow (hdecay c hc hca)
            (Real.exp_pos _).le (pow_nonneg (le_trans (by norm_num) hscaleFactorGe) _)
        _ = wordFactor * jetBound *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
          simp [wordFactor]; ring
    · have hne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
      have hlt : c < a := by
        rcases lt_or_eq_of_le (le_of_not_gt hca) with h | h
        · exact h
        · exact (hne h).elim
      have hzeroJet : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (vU (.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)))
            (G.test.input z)‖ ≤ 0 := by
        intro q hq
        rw [hchildJetZero c hcTerms hlt q]
        simp
      have hfC : ∀ q, q.Sublist word →
          ‖complexIndependentJet q
            (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y))
            (G.test.input z)‖ ≤
            max 1 ‖((a - c : ℝ) : ℂ)‖ ^ word.length *
              Real.exp ((a - c) * Z.re) := by
        intro q hq
        have hsub := terminalExpSubword_norm_le coordIndex (((a - c : ℝ) : ℂ))
          word q hq (G.test.input z)
        have hfun : (fun y => Complex.exp (((a - c : ℝ) : ℂ) * y coordIndex)) =
            (fun y => Complex.exp (((a - c : ℝ) : ℂ) * coordFun y)) := by
          funext y
          simp [coordFun, coordIndex]
        have hre : ((((a - c : ℝ) : ℂ) * (G.test.input z) coordIndex).re) =
            (a - c) * Z.re := by
          rw [show (G.test.input z) coordIndex = coordFun (G.test.input z) by
            simp [coordFun, coordIndex], hcoordZ, Complex.re_ofReal_mul]
        rw [hfun, hre] at hsub
        exact hsub
      have hmul := terminalMulJet_norm_le hU
        (terminalExpCoord_contDiff coordIndex (((a - c : ℝ) : ℂ))).contDiffOn
        (hatomSmooth _ (terminalTransition_child_atom_mem (C := C) sign p
          (prefixCoefficients ell p) terms hcTerms)) word hxU hfC hzeroJet
      have hzero : complexIndependentJet word (gapFun c) (G.test.input z) = 0 := by
        have hle : ‖complexIndependentJet word (gapFun c) (G.test.input z)‖ ≤ 0 := by
          simpa [gapFun] using hmul
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hzero]
      simp [wordFactor]
      positivity
  have hremLength : (remTerms.length : ℝ) ≤ childCount := by
    have hTrSubset : Tr.truncation.terms ⊆ boundedChildren sign := by
      intro c hc
      exact (hchildData c (by simpa [terms] using Finset.mem_toList.mpr hc)).2.2
    have hnat : remTerms.length ≤ (boundedChildren sign).card := by
      calc
        remTerms.length ≤ terms.length := List.length_filter_le _ _
        _ = Tr.truncation.terms.card := by simp [terms]
        _ ≤ (boundedChildren sign).card := Finset.card_le_card hTrSubset
    have hcast : (remTerms.length : ℝ) ≤ ((boundedChildren sign).card : ℝ) := by
      exact_mod_cast hnat
    have hcard : ((boundedChildren sign).card : ℝ) ≤ childCount := by
      cases sign with
      | false => exact le_max_right _ _
      | true => exact le_max_left _ _
    exact hcast.trans hcard
  have hremNorm : ‖complexIndependentJet word remFun (G.test.input z)‖ ≤
      wordInflation * childCount * jetBound *
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
    rw [terminalIndependentJet_listSum remTerms gapFun hU hgapSmooth word hxU]
    calc
      ‖(remTerms.map fun c =>
          complexIndependentJet word (gapFun c) (G.test.input z)).sum‖ ≤
          ((remTerms.map fun c =>
            complexIndependentJet word (gapFun c) (G.test.input z)).map
            fun w => ‖w‖).sum := terminalListNormSum_le _
      _ = (remTerms.map fun c =>
          ‖complexIndependentJet word (gapFun c) (G.test.input z)‖).sum := by
        simp only [List.map_map, Function.comp_def]
      _ ≤ (remTerms.map fun _ => wordFactor * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)).sum :=
        List.sum_le_sum hgapNorm
      _ = (remTerms.length : ℝ) * (wordFactor * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by
        simp [mul_assoc]
      _ ≤ childCount * (wordFactor * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by
        apply mul_le_mul_of_nonneg_right hremLength
        exact mul_nonneg (mul_nonneg hwordFactorNonneg hjetBoundNonneg) (Real.exp_pos _).le
      _ ≤ wordInflation * childCount * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by
        have htailNonneg : 0 ≤ childCount * jetBound *
            Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
          mul_nonneg (mul_nonneg hchildCountNonneg hjetBoundNonneg)
            (Real.exp_pos _).le
        calc
          childCount * (wordFactor * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) =
              wordFactor * (childCount * jetBound *
                Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) := by ring
          _ ≤ wordInflation * (childCount * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re)) :=
            mul_le_mul_of_nonneg_right hwordFactorLe htailNonneg
          _ = wordInflation * childCount * jetBound *
              Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
  have htotal : wordInflation * G.coupled.bounds.constant +
      wordInflation * childCount * jetBound ≤ jetInflation := by
    have hformula : jetInflation =
        wordInflation * (G.coupled.bounds.constant + childCount * jetBound) := rfl
    rw [hformula]
    apply le_of_eq
    ring
  calc
    ‖(hEval sign).jet word z‖ ≤
        ‖complexIndependentJet word scaledFun (G.test.input z)‖ +
          ‖complexIndependentJet word remFun (G.test.input z)‖ := by
      rw [hjetSum]
      exact norm_add_le _ _
    _ ≤ wordInflation * G.coupled.bounds.constant *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) +
        wordInflation * childCount * jetBound *
          Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
      add_le_add hscaledNorm hremNorm
    _ = (wordInflation * G.coupled.bounds.constant +
          wordInflation * childCount * jetBound) *
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) := by ring
    _ ≤ jetInflation *
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
      mul_le_mul_of_nonneg_right htotal (Real.exp_pos _).le
    _ ≤ terminalConstant *
        Real.exp (-sourcePrecision * G.test.path.joinCost p z.re) :=
      mul_le_mul_of_nonneg_right hjetLe (Real.exp_pos _).le

end TerminalSourceInputs

end Hilbert16.ZeroTargets
