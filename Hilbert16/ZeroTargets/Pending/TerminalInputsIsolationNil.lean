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
# The isolation estimate for the empty word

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

/-- The isolation estimate of the value itself.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem isolation_nil (I : TerminalSourceInputs G a last) (sign : Bool)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ G.request.derivatives)
    (hnil : word = []) (z : ℂ)
    (hz : z ∈ (I.narrowing.geometry.room sign p).collar) (hzleft : I.leftEdge < z.re) :
    ‖(I.evaluation sign).jet word z‖ ≤
      I.terminalConstant * Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
  classical
  subst word
  let budget : ℝ := I.budget sign
  have hab : a < budget := by simpa [budget] using I.budget_gt sign
  let t : TransitionRequest m := ⟨sign, p, prefixCoefficients ell p, budget⟩
  have hrequest' : t ∈ G.request.transitions := by
    simpa [t, budget] using I.budget_transition sign
  let Tr := G.coupled.bounds.transition t hrequest'
  have hzold : z ∈ (G.test.geometry.room sign p).collar :=
    terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
  have hzfringe : z ∈ (G.test.geometry.room sign p).fringe :=
    terminalRoom_collar_subset_fringe (G.test.geometry.room sign p) hzold
  have hleftLe : I.left ≤ I.leftEdge := by
    exact I.left_le_leftEdge
  have hreadyFar : G.control.far.threshold.Ready G.test.path z.re :=
    I.left_ready z.re (hleftLe.trans hzleft.le)
  have hreadyBounds : G.coupled.bounds.threshold.Ready G.test.path z.re :=
    G.control.far.packet_ready () z.re hreadyFar
  have hw := I.inWindow_of_leftEdge hzleft.le
  have hadmitted : z ∈ G.test.admittedRegion G.coupled.bounds.threshold sign p .fringe :=
    ⟨hzfringe, hw⟩
  have herrorZ : G.test.geometry.error.value z.re ≤ 1 / 100 :=
    I.left_error z.re (hleftLe.trans hzleft.le)
  have hrate : 0 < G.test.path.rate p z.re :=
    G.test.geometry.rates_positive sign p z.re hzold.1.1
  have hwidth := G.test.geometry.collar_width_quarter sign p z.re hzold.1.1
  have hthin := terminalQuarterCollarThin (G.test.path.rate p z.re)
    (G.test.geometry.epsilon p) ((G.test.geometry.room sign p).collarWidth z.re)
    (G.test.geometry.error.value z.re) hrate (G.test.geometry.epsilon_positive p).le
    (G.test.geometry.error.nonnegative z.re) herrorZ hwidth
  have hscaleLower := terminalCollarScale_re_lower G.test.geometry sign p z hzold hthin
  have htail := Tr.estimate () [] hword z hadmitted
  let margin := Real.exp (-G.test.geometry.error.value z.re) * G.test.geometry.epsilon p / 2
  have hRe : margin * G.test.path.joinCost p z.re ≤
      ((G.test.geometry.determination sign p).scale p z).re := by
    simpa [margin, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaleLower
  have hscaledTail := terminalScaledRemainderConst budget a margin
    (G.test.path.joinCost p z.re) G.coupled.bounds.constant
    ((G.test.geometry.determination sign p).scale p z)
    ((Tr.evaluation ()).jet [] z) hab.le hRe G.coupled.bounds.constant_positive.le htail
  have hminimumGapPositive (s : Bool) :
      0 < (I.positiveGaps s).min'
        ⟨I.budget s - a, Finset.mem_insert_self _ _⟩ := by
    have hmem := Finset.min'_mem (I.positiveGaps s)
      ⟨I.budget s - a, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp hmem with heq | hgap
    · rw [heq]
      linarith [I.budget_gt s]
    · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hgap
      rw [← heq]
      exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
  have hglobalGapPositive : 0 < I.globalGap := by
    dsimp [TerminalSourceInputs.globalGap]
    exact lt_min (hminimumGapPositive true) (hminimumGapPositive false)
  have hglobalGapLe (s : Bool) : I.globalGap ≤
      (I.positiveGaps s).min' ⟨I.budget s - a, Finset.mem_insert_self _ _⟩ := by
    cases s <;> simp [TerminalSourceInputs.globalGap]
  have hglobalGapBudget : I.globalGap ≤ budget - a := by
    dsimp [budget]
    exact (hglobalGapLe sign).trans
      (Finset.min'_le (I.positiveGaps sign) _
        (Finset.mem_insert_self _ _))
  have hmarginLowerPositive : 0 < I.marginLower := by
    dsimp [TerminalSourceInputs.marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  have hmarginLowerLe : I.marginLower ≤ margin := by
    have hexp : Real.exp (-(1 / 100 : ℝ)) ≤
        Real.exp (-G.test.geometry.error.value z.re) := by
      apply Real.exp_le_exp.mpr
      linarith
    dsimp [TerminalSourceInputs.marginLower, margin]
    calc
      Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2 =
          Real.exp (-(1 / 100 : ℝ)) * (G.test.geometry.epsilon p / 2) := by ring
      _ ≤ Real.exp (-G.test.geometry.error.value z.re) *
            (G.test.geometry.epsilon p / 2) :=
          mul_le_mul_of_nonneg_right hexp
            (div_nonneg (G.test.geometry.epsilon_positive p).le (by norm_num))
      _ = Real.exp (-G.test.geometry.error.value z.re) *
            G.test.geometry.epsilon p / 2 := by ring
  have hsourceBudgetMargin : I.sourcePrecision ≤ (budget - a) * margin := by
    have hsourceGap : I.sourcePrecision ≤ I.globalGap * I.marginLower / 2 := by
      dsimp [TerminalSourceInputs.sourcePrecision]
      exact min_le_right _ _
    have hgapNonneg : 0 ≤ budget - a := sub_nonneg.mpr hab.le
    have hglobalMarginNonneg : 0 ≤ I.globalGap * I.marginLower :=
      mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le
    calc
      I.sourcePrecision ≤ I.globalGap * I.marginLower / 2 := hsourceGap
      _ ≤ I.globalGap * I.marginLower :=
        div_le_self hglobalMarginNonneg (by norm_num : (1 : ℝ) ≤ 2)
      _ ≤ (budget - a) * I.marginLower :=
        mul_le_mul_of_nonneg_right hglobalGapBudget hmarginLowerPositive.le
      _ ≤ (budget - a) * margin :=
        mul_le_mul_of_nonneg_left hmarginLowerLe hgapNonneg
  have hjoinNonneg : 0 ≤ G.test.path.joinCost p z.re :=
    div_nonneg (Real.exp_pos _).le hrate.le
  have hscaledTailBound :
      ‖Complex.exp ((a : ℂ) * (G.test.geometry.determination sign p).scale p z) *
        (Tr.evaluation ()).jet [] z‖ ≤
          G.coupled.bounds.constant *
            Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
    calc
      _ ≤ G.coupled.bounds.constant *
          Real.exp (-(budget - a) * margin * G.test.path.joinCost p z.re) := hscaledTail
      _ ≤ G.coupled.bounds.constant *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
        apply mul_le_mul_of_nonneg_left _ G.coupled.bounds.constant_positive.le
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hsourceBudgetMargin hjoinNonneg
        linarith
  let terms := Tr.truncation.terms.toList
  let remTerms := terms.filter (· ≠ a)
  have htermsNodup : terms.Nodup := by
    simpa [terms] using (Finset.nodup_toList Tr.truncation.terms)
  let reading : PacketAtom C → ComplexSpace (n + k) → ℂ :=
    fun atom _ => (PacketAtom.evaluation (G.evaluation ())) atom |>.jet [] z
  obtain ⟨vIso, hEvalJet, hEvalAtoms⟩ :=
    terminalFormula_empty_at_atoms (I.evaluation sign) ⟨hz, hw⟩
  have hlogAtom : PacketAtom.logarithm (C := C) sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms]
  have hprefixAtom : PacketAtom.raw (C := C) sign
      ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
        (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms]
  have hselectedAtom : PacketAtom.raw (C := C) sign
      (PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms]
  have hEvalFormula : (I.evaluation sign).jet [] z =
      (childIsolationFormula C sign p ell a).eval reading (G.test.input z) := by
    calc
      _ = (childIsolationFormula C sign p ell a).eval vIso (G.test.input z) := hEvalJet
      _ = Complex.exp ((a : ℂ) * Complex.exp
            (vIso (.logarithm sign p p) (G.test.input z))) *
          vIso (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) -
          vIso (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
            (G.test.input z) := terminalFormula_eval vIso sign p ell a (G.test.input z)
      _ = Complex.exp ((a : ℂ) * Complex.exp
            (reading (.logarithm sign p p) (G.test.input z))) *
          reading (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) -
          reading (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
            (G.test.input z) := by
          rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom,
            hEvalAtoms _ hselectedAtom]
      _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) :=
          (terminalFormula_eval reading sign p ell a (G.test.input z)).symm
  have hTrRead := terminalTransition_empty_jet_at_reading
    sign p ell terms (Tr.evaluation ()) hadmitted
  let Z : ℂ := (G.test.geometry.determination sign p).scale p z
  have hZRead : Complex.exp (reading (.logarithm sign p p) (G.test.input z)) = Z := by
    change Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z) = _
    rw [(G.evaluation ()).logarithm_identity sign p p z hzold.1]
    simpa [Z, BandDetermination.scale]
  have hEvalDiff : (I.evaluation sign).jet [] z -
      Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
        (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
          Complex.exp ((a : ℂ) * Z) *
            (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
              reading (G.test.input z) := by
    rw [hEvalFormula, hTrRead]
  let rawChildJet : ℝ → ℂ := fun c =>
    ((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z
  have hAll :
      (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
          Complex.exp ((a : ℂ) * Z) *
            (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
              reading (G.test.input z) =
        (terms.map fun (c : ℝ) =>
          Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
          rawChildJet a := by
    have h := terminalChildIsolation_all_terms reading sign p ell a terms
      (G.test.input z)
    dsimp only at h
    rw [hZRead] at h
    simpa [rawChildJet, reading, PacketAtom.evaluation] using h
  have hAllDiff : (I.evaluation sign).jet [] z -
      Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
        (terms.map fun (c : ℝ) =>
          Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
          rawChildJet a := by
    calc
      _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
            Complex.exp ((a : ℂ) * Z) *
              (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                reading (G.test.input z) := hEvalDiff
      _ = _ := hAll
  have hordinaryRange := G.test.room_ordinary_range hzold.1
  have hordinaryK : G.test.ordinary.value z ∈ I.compact sign :=
    I.larger_subset sign hordinaryRange.2
  have hchildData (c : ℝ) (hc : c ∈ terms) :
      c ∈ C.tree.children sign p (prefixCoefficients ell p) ∧
        c < max 0 budget + 1 ∧ c ∈ I.boundedChildren sign := by
    have hcFin : c ∈ Tr.truncation.terms :=
      Finset.mem_toList.mp (by simpa [terms] using hc)
    have hExact := (Tr.truncation.exact_terms c).mp hcFin
    have hBudget := Tr.truncation_terms c hcFin
    have hBudget' : c < max 0 budget + 1 := by simpa [t, budget] using hBudget
    have hset : c ∈ C.tree.children sign p (prefixCoefficients ell p) ∩
        Set.Iio (max 0 (I.budget sign) + 1) := ⟨hExact.1, by simpa [budget] using hBudget'⟩
    exact ⟨hExact.1, hBudget', (I.boundedChildren_finite sign).mem_toFinset.mpr hset⟩
  have hcoeffRoom (c : ℝ) (hc : c ∈ terms) :
      G.request.ordinary.larger ⊆
        (C.coefficient sign (Function.update ell p c)).domain := by
    obtain ⟨hcChild, hcBudget, _⟩ := hchildData c hc
    calc
      G.request.ordinary.larger ⊆ I.compact sign := I.larger_subset sign
      _ ⊆ (C.coefficient sign (Function.update ell p c)).domain :=
        I.compact_domain sign c (Or.inr hcChild) (by simpa [budget] using hcBudget)
  have hrawEqValue (c : ℝ) (hc : c ∈ terms) :
      rawChildJet c =
        (C.coefficient sign (Function.update ell p c)).value
          (G.test.ordinary.value z) := by
    have hAtom := terminalTransition_child_atom_mem (C := C) sign p
      (prefixCoefficients ell p) terms hc
    have hzRaw := (Tr.evaluation ()).atom_domains
      (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) hAtom hadmitted
    exact terminalRawValue_eq_coefficient G sign c last hzold.1 hzRaw
      (hcoeffRoom c hc)
  have hrawBound : ∀ c ∈ terms, ‖rawChildJet c‖ ≤ I.coefficientBound := by
    intro c hc
    obtain ⟨hcChild, hcBudget, _⟩ := hchildData c hc
    rw [hrawEqValue c hc]
    exact I.coefficient_bound sign c hcChild
      (by simpa [budget] using hcBudget) (G.test.ordinary.value z) hordinaryK
  have hgapRemainder : ∀ c ∈ remTerms, a < c →
      I.sourcePrecision ≤ (c - a) * margin := by
    intro c hc hca
    have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
    obtain ⟨_, _, hcBounded⟩ := hchildData c hcTerms
    have hLater : c ∈ (I.boundedChildren sign).filter (fun c => decide (a < c)) := by
      apply Finset.mem_filter.mpr
      exact ⟨hcBounded, by simp [hca]⟩
    have hGap : c - a ∈
        ((I.boundedChildren sign).filter (fun c => decide (a < c))).image (fun c => c - a) :=
      Finset.mem_image.mpr ⟨c, hLater, rfl⟩
    have hmin := Finset.min'_le (I.positiveGaps sign) (c - a)
      (Finset.mem_insert_of_mem hGap)
    have hglobal : I.globalGap ≤ c - a := (hglobalGapLe sign).trans hmin
    have hsourceHalf : I.sourcePrecision ≤ I.globalGap * I.marginLower / 2 := by
      dsimp [TerminalSourceInputs.sourcePrecision]
      exact min_le_right _ _
    have hglobalProduct : I.globalGap * I.marginLower ≤ (c - a) * I.marginLower :=
      mul_le_mul_of_nonneg_right hglobal hmarginLowerPositive.le
    have hhalfLe : I.globalGap * I.marginLower / 2 ≤ I.globalGap * I.marginLower :=
      div_le_self (mul_nonneg hglobalGapPositive.le hmarginLowerPositive.le)
        (by norm_num : (1 : ℝ) ≤ 2)
    calc
      I.sourcePrecision ≤ I.globalGap * I.marginLower / 2 := hsourceHalf
      _ ≤ I.globalGap * I.marginLower := hhalfLe
      _ ≤ (c - a) * I.marginLower := hglobalProduct
      _ ≤ (c - a) * margin :=
        mul_le_mul_of_nonneg_left hmarginLowerLe (sub_nonneg.mpr hca.le)
  have hzeroRemainder : ∀ c ∈ remTerms, ¬ a < c → rawChildJet c = 0 := by
    intro c hc hnot
    have hcTerms : c ∈ terms := (List.mem_filter.mp hc).1
    have hne : c ≠ a := of_decide_eq_true (List.mem_filter.mp hc).2
    have hcle : c ≤ a := le_of_not_gt hnot
    have hca : c < a := by
      rcases lt_or_eq_of_le hcle with h | h
      · exact h
      · exact (hne h).elim
    obtain ⟨hcChild, _, _⟩ := hchildData c hcTerms
    have hEarlier : c ∈ earlierChildSet C p ell a := by
      change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
        c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a
      cases sign with
      | false => exact ⟨Or.inr hcChild, hca⟩
      | true => exact ⟨Or.inl hcChild, hca⟩
    have hzeroCoeff := I.earlier_room c hEarlier sign
      (G.test.ordinary.value z) hordinaryRange.2
    rw [hrawEqValue c hcTerms]
    exact hzeroCoeff
  have hIsoRemainder : (I.evaluation sign).jet [] z -
      Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z =
        (remTerms.map fun (c : ℝ) =>
          Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum := by
    by_cases haTerm : a ∈ Tr.truncation.terms
    · have haList : a ∈ terms := by
        simpa [terms] using (Finset.mem_toList.mpr haTerm)
      have hsplit := terminalChildIsolation_sub_scaled_transition reading sign p ell a
        terms htermsNodup haList (G.test.input z)
      calc
        _ = (childIsolationFormula C sign p ell a).eval reading (G.test.input z) -
              Complex.exp ((a : ℂ) * Z) *
                (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
                  reading (G.test.input z) := hEvalDiff
        _ = _ := by
          dsimp only at hsplit
          rw [hZRead] at hsplit
          simpa [remTerms, rawChildJet, reading, PacketAtom.evaluation] using hsplit
    · have haNotTerms : a ∉ terms := by
        intro haList
        exact haTerm (Finset.mem_toList.mp (by simpa [terms] using haList))
      have hcutoff : a < Tr.truncation.cutoff := hab.trans Tr.truncation.deeper
      have haNotChild : a ∉ C.tree.children sign p (prefixCoefficients ell p) := by
        intro haChild
        have haFin : a ∈ Tr.truncation.terms :=
          (Tr.truncation.exact_terms a).2 ⟨haChild, hcutoff⟩
        exact haNotTerms (by simpa [terms] using (Finset.mem_toList.mpr haFin))
      have hzSelected : z ∈ (G.evaluation ()).domain sign
          (PacketLabel.child p (prefixCoefficients ell p) a) :=
        (I.evaluation sign).atom_domains
          (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
          hselectedAtom ⟨hz, hw⟩
      obtain ⟨W, r, _, hzW, _, hlocal⟩ :=
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z hzSelected
      obtain ⟨hin, hjets⟩ := hlocal z ⟨hzW, hzSelected⟩
      have hselectedValueZero := C.absent_raw sign p (prefixCoefficients ell p) a
        haNotChild r (G.test.input z) hin
      have hselectedJetZero : rawChildJet a = 0 := by
        change ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z = 0
        have hjet0 : ((G.evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
              (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value
                r (G.test.input z) := by
          simpa only [complexIndependentJet] using hjets []
        rw [hjet0]
        exact hselectedValueZero
      have hfilter : terms.filter (· ≠ a) = terms :=
        terminalFilter_ne_of_not_mem haNotTerms
      calc
        _ = (terms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum -
                rawChildJet a := hAllDiff
        _ = (remTerms.map fun (c : ℝ) =>
              Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum := by
          rw [hselectedJetZero]
          simp [remTerms, hfilter]
  have hTrSubset : Tr.truncation.terms ⊆ I.boundedChildren sign := by
    intro c hc
    have hcTerms : c ∈ terms := by
      simpa [terms] using (Finset.mem_toList.mpr hc)
    exact (hchildData c hcTerms).2.2
  have hremLengthNat : remTerms.length ≤ (I.boundedChildren sign).card := by
    calc
      remTerms.length ≤ terms.length := List.length_filter_le _ _
      _ = Tr.truncation.terms.card := by simp [terms]
      _ ≤ (I.boundedChildren sign).card := Finset.card_le_card hTrSubset
  have hchildCountNonneg : 0 ≤ I.childCount := by
    dsimp [TerminalSourceInputs.childCount]
    positivity
  have hremLength : (remTerms.length : ℝ) ≤ I.childCount := by
    have hlenCast : (remTerms.length : ℝ) ≤ (I.boundedChildren sign).card := by
      exact_mod_cast hremLengthNat
    have hcardCount : ((I.boundedChildren sign).card : ℝ) ≤ I.childCount := by
      change ((I.boundedChildren sign).card : ℝ) ≤
        max ((I.boundedChildren true).card : ℝ) ((I.boundedChildren false).card : ℝ)
      cases sign with
      | false => exact le_max_right _ _
      | true => exact le_max_left _ _
    exact hlenCast.trans hcardCount
  have hfiniteSumBound :
      ‖(remTerms.map fun (c : ℝ) =>
        Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ ≤
          (remTerms.length : ℝ) * I.coefficientBound *
            Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
    exact terminalFiniteGapTermSum_bound (Z := Z) (terms := remTerms)
      a margin (G.test.path.joinCost p z.re) I.sourcePrecision I.coefficientBound
      hjoinNonneg hRe I.coefficientBound_nonneg rawChildJet hgapRemainder
      hzeroRemainder (fun c hc => hrawBound c (List.mem_filter.mp hc).1)
  have hremNorm :
      ‖(remTerms.map fun (c : ℝ) =>
        Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ ≤
          I.childCount * I.coefficientBound *
            Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
    calc
      _ ≤ (remTerms.length : ℝ) * I.coefficientBound *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := hfiniteSumBound
      _ ≤ I.childCount * I.coefficientBound *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hremLength I.coefficientBound_nonneg
        · exact (Real.exp_pos _).le
  have hscaleFactorNonneg : 0 ≤ I.scaleFactor := by
    dsimp [TerminalSourceInputs.scaleFactor]
    positivity
  have hwordInflationNonneg : 0 ≤ I.wordInflation := by
    dsimp [TerminalSourceInputs.wordInflation]
    apply Finset.sum_nonneg
    intro w hw
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg hscaleFactorNonneg _)
  have hjetInflationNonneg : 0 ≤ I.jetInflation := by
    dsimp [TerminalSourceInputs.jetInflation]
    exact mul_nonneg hwordInflationNonneg
      (add_nonneg G.coupled.bounds.constant_positive.le
        (mul_nonneg hchildCountNonneg I.jetBound_nonneg))
  have hconstBase : G.coupled.bounds.constant + I.childCount * I.coefficientBound ≤
      I.terminalConstant := by
    have hsourceTerm : 0 ≤ G.coupled.commonBound * Real.exp I.sourceFactor :=
      mul_nonneg G.coupled.commonBound_positive.le (Real.exp_pos _).le
    calc
      G.coupled.bounds.constant + I.childCount * I.coefficientBound ≤
          G.coupled.bounds.constant + I.childCount * I.coefficientBound +
            (G.coupled.commonBound * Real.exp I.sourceFactor + I.jetInflation + 1) :=
        le_add_of_nonneg_right
          (add_nonneg (add_nonneg hsourceTerm hjetInflationNonneg)
            (by norm_num : (0 : ℝ) ≤ 1))
      _ = I.terminalConstant := by
        dsimp [TerminalSourceInputs.terminalConstant]
        ring
  have hvalueEq : (I.evaluation sign).jet [] z =
      Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z +
        (remTerms.map fun (c : ℝ) =>
          Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum :=
    calc
      (I.evaluation sign).jet [] z =
          (remTerms.map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum +
              Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z :=
        (sub_eq_iff_eq_add).mp hIsoRemainder
      _ = _ := add_comm _ _
  calc
    ‖(I.evaluation sign).jet [] z‖ =
        ‖Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z +
          (remTerms.map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ := by
          rw [hvalueEq]
    _ ≤ ‖Complex.exp ((a : ℂ) * Z) * (Tr.evaluation ()).jet [] z‖ +
          ‖(remTerms.map fun (c : ℝ) =>
            Complex.exp (((a - c : ℝ) : ℂ) * Z) * rawChildJet c).sum‖ :=
      norm_add_le _ _
    _ ≤ G.coupled.bounds.constant *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) +
        I.childCount * I.coefficientBound *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) :=
      add_le_add hscaledTailBound hremNorm
    _ = (G.coupled.bounds.constant + I.childCount * I.coefficientBound) *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := by ring
    _ ≤ I.terminalConstant * Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) :=
      mul_le_mul_of_nonneg_right hconstBase (Real.exp_pos _).le

end TerminalSourceInputs

end Hilbert16.ZeroTargets
