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
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Retest.FormalArray
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalInputsIsolationNil
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The terminal value on the narrowed collar

Past the first left edge the normalized value on the narrowed terminal collar is the terminal child's
ordinary coefficient up to the isolation error, and both are bounded on the compact ordinary room.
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

/-- The precision of the terminal source is positive: it is the minimum of two positive halves. -/
private theorem collarSourcePrecisionPos (I : TerminalSourceInputs G a last) :
    0 < I.sourcePrecision := by
  have hgap : 0 < I.globalGap := by
    have hmin : ∀ sign : Bool,
        0 < (I.positiveGaps sign).min'
          ⟨I.budget sign - a, Finset.mem_insert_self _ _⟩ := by
      intro sign
      have hmem := Finset.min'_mem (I.positiveGaps sign)
        ⟨I.budget sign - a, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hmem with heq | hpos
      · rw [heq]
        linarith [I.budget_gt sign]
      · obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hpos
        rw [← heq]
        exact sub_pos.mpr (of_decide_eq_true (Finset.mem_filter.mp hc).2)
    have htrue := hmin true
    have hfalse := hmin false
    simp only [globalGap]
    exact lt_min htrue hfalse
  have hmargin : 0 < I.marginLower := by
    simp only [marginLower]
    exact div_pos (mul_pos (Real.exp_pos _) (G.test.geometry.epsilon_positive p))
      (by norm_num)
  simp only [sourcePrecision]
  exact lt_min (div_pos G.coupled.sourcePrecision_positive (by norm_num))
    (div_pos (mul_pos hgap hmargin) (by norm_num))

/-- The terminal constant is positive: its last summand is one and every other
summand is nonnegative. -/
private theorem collarTerminalConstantPos (I : TerminalSourceInputs G a last) :
    0 < I.terminalConstant := by
  have hsource : 0 < G.coupled.commonBound * Real.exp I.sourceFactor :=
    mul_pos G.coupled.commonBound_positive (Real.exp_pos _)
  have hchildCount : 0 ≤ I.childCount := by
    simp only [childCount]
    positivity
  have hscale : 1 ≤ I.scaleFactor := by
    simp only [scaleFactor]
    exact (le_max_left (1 : ℝ) |a|).trans (le_max_left _ _)
  have hword : 0 ≤ I.wordInflation := by
    simp only [wordInflation]
    refine Finset.sum_nonneg (fun w _ => ?_)
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hscale) _)
  have hbounds : 0 < G.coupled.bounds.constant := G.coupled.bounds.constant_positive
  have hjet : 0 ≤ I.jetInflation := by
    simp only [jetInflation]
    exact mul_nonneg hword
      (add_nonneg hbounds.le (mul_nonneg hchildCount I.jetBound_nonneg))
  have hproduct : 0 ≤ I.childCount * I.coefficientBound :=
    mul_nonneg hchildCount I.coefficientBound_nonneg
  simp only [terminalConstant]
  linarith

/-- The normalized value on the narrowed terminal collar is bounded past the first left edge.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem collar_bound (I : TerminalSourceInputs G a last) (sign : Bool) (z : ℂ)
    (hz : z ∈ (I.narrowing.geometry.room sign p).collar) (hzleft : I.leftEdge < z.re) :
    ‖I.value sign z‖ ≤ I.terminalConstant + I.coefficientBound := by
  classical
  have hleftCommon : G.test.geometry.commonStart ≤ I.leftEdge := by
    simp only [leftEdge]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have huCommon : G.test.geometry.commonStart < z.re := hleftCommon.trans_lt hzleft
  have huStart : (G.test.geometry.room sign p).start < z.re := by
    rw [G.test.geometry.common_start]
    exact huCommon
  have hzold : z ∈ (G.test.geometry.room sign p).collar :=
    terminalNarrowRoom_collar_subset G.test.geometry p sign p hz
  have hcontourRoom : z ∈ (G.test.geometry.room sign p).domain := hzold.1
  have hgoodEq : (I.narrowing.geometry.room sign p).good z.re =
      (G.test.geometry.room sign p).good z.re := by
    change (terminalNarrowRoom G.test.geometry p sign p).good z.re = _
    exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) z.re
  have hwidthN : (I.narrowing.geometry.room sign p).collarWidth z.re ≤
      (G.test.geometry.room sign p).collarWidth z.re := by
    change (terminalNarrowRoom G.test.geometry p sign p).collarWidth z.re ≤ _
    exact terminalNarrowRoom_collarWidth_le G.test.geometry p sign p huStart
  have htop : signedHeight sign z < (G.test.geometry.room sign p).good z.re +
      (G.test.geometry.room sign p).collarWidth z.re := by
    have habs := hz.2
    rw [hgoodEq] at habs
    obtain ⟨_, hut⟩ := abs_lt.mp habs
    linarith
  have hbelowSide : signedHeight sign z < (G.test.geometry.room sign p).side z.re := by
    have hord := (G.test.geometry.room sign p).ordered z.re huStart
    have hgs := hord.2.1
    have hsw := (G.test.geometry.room sign p).side_positive z.re huStart
    linarith
  have hinterior : z ∈ coupledInterior G.test.geometry sign p p := by
    refine ⟨hcontourRoom, ?_, fun hcon => absurd hcon (lt_irrefl p)⟩
    intro hpos
    let prev : Fin m := ⟨p.val - 1, by omega⟩
    change (G.test.geometry.room sign prev).good z.re +
      (G.test.geometry.room sign prev).collarWidth z.re < signedHeight sign z
    have hnextval : prev.val + 1 = p.val := by
      simp only [prev]
      omega
    have hnext : prev.val + 1 < m := by rw [hnextval]; exact p.isLt
    have hsucc : (⟨prev.val + 1, hnext⟩ : Fin m) = p := Fin.ext hnextval
    have hstartPrev : (G.test.geometry.room sign prev).start < z.re := by
      rw [G.test.geometry.common_start]
      exact huCommon
    have hprevOrdered := (G.test.geometry.room sign prev).ordered z.re hstartPrev
    have hprevSideWidth := (G.test.geometry.room sign prev).side_positive z.re hstartPrev
    have hcont := G.test.geometry.contours_nested sign prev hnext z.re huCommon
    rw [hsucc] at hcont
    have hlow : (G.test.geometry.room sign p).good z.re -
        (G.test.geometry.room sign p).collarWidth z.re < signedHeight sign z := by
      have habs := hz.2
      rw [hgoodEq] at habs
      obtain ⟨hlo, _⟩ := abs_lt.mp habs
      linarith
    have hprevGS := hprevOrdered.2.1
    linarith
  have hcoupledOld : z ∈ coupledDomain G.test.geometry sign p := by
    refine ⟨p, le_rfl, hcontourRoom, ?_⟩
    split_ifs with hcon
    · exact htop
    · exact hbelowSide
  let piece := (G.coupled.packet () sign).piece p le_rfl
  obtain ⟨vPiece, hpiece, hatomPiece⟩ :=
    terminalFormula_empty_at_atoms piece ⟨hcontourRoom, I.prefix_domain hz hzleft⟩
  have hprefixAtom : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (coupledFormula (C := C) sign p p ell).atoms := by
    simp [coupledFormula, PacketFormula.atoms]
  have hparent : (G.coupled.packet () sign).value z =
      ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
    calc
      (G.coupled.packet () sign).value z = piece.jet [] z :=
        (G.coupled.packet () sign).interior_identity p le_rfl z hinterior hcoupledOld
          (I.inWindow_of_leftEdge hzleft.le)
      _ = (coupledFormula (C := C) sign p p ell).eval vPiece (G.test.input z) := hpiece
      _ = vPiece (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) (G.test.input z) :=
        terminalCoupledFormula_sameBand_eval vPiece sign p ell (G.test.input z)
      _ = ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z :=
        hatomPiece _ hprefixAtom
  have hchildDomainChild : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) a) := by
    exact (I.evaluation sign).atom_domains
      (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a))
      (by simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms])
      ⟨hz, I.inWindow_of_leftEdge hzleft.le⟩
  have hchildDomain : z ∈ (G.evaluation ()).domain sign
      (PacketLabel.leaf m (Function.update ell p a)) := by
    have hcopy := hchildDomainChild
    rw [terminalChildLabel_eq_leaf p last ell a] at hcopy
    exact hcopy
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
    ((G.evaluation ()).raw sign (PacketLabel.leaf m (Function.update ell p a))).locally_represented
      z hchildDomain
  have hlocalAt := hlocal z ⟨hzW, hchildDomain⟩
  have hrawDomain : G.test.input z ∈
      (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).domain r :=
    hlocalAt.1
  have hrawJet : ((G.evaluation ()).raw sign
      (PacketLabel.leaf m (Function.update ell p a))).jet [] z =
      (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).value r (G.test.input z) := by
    simpa only [complexIndependentJet] using hlocalAt.2 []
  have hchildBound : ‖((G.evaluation ()).raw sign
      (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤ I.coefficientBound := by
    by_cases hmem : a ∈ C.tree.children sign p (prefixCoefficients ell p)
    · rw [terminalChildLabel_eq_leaf p last ell a]
      have hordinary := (G.test.room_ordinary_range hcontourRoom).2
      have hK : G.test.ordinary.value z ∈ I.compact sign :=
        I.larger_subset sign hordinary
      have hcoeffDomain : G.test.ordinary.value z ∈
          (C.coefficient sign (Function.update ell p a)).domain :=
        I.coefficient_room sign hordinary
      have hcoeffInput : (fun j : Fin n => (G.test.input z) (Fin.castAdd k j)) ∈
          (C.coefficient sign (Function.update ell p a)).domain := by
        simpa [PacketTest.input] using hcoeffDomain
      have hterminal := C.terminal_identity sign (Function.update ell p a) r
        (G.test.input z) hrawDomain hcoeffInput
      have hterminal' : (C.raw sign (PacketLabel.leaf m (Function.update ell p a))).value r
          (G.test.input z) =
          (C.coefficient sign (Function.update ell p a)).value (G.test.ordinary.value z) := by
        simpa [PacketTest.input] using hterminal
      rw [hrawJet, hterminal']
      exact I.coefficient_bound sign a hmem
        (by linarith [I.budget_gt sign, le_max_right (0 : ℝ) (I.budget sign)]) _ hK
    · obtain ⟨W', r', _, hzW', _, hlocal'⟩ :=
        ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z
          hchildDomainChild
      have hlocalAt' := hlocal' z ⟨hzW', hchildDomainChild⟩
      have hzero := C.absent_raw sign p (prefixCoefficients ell p) a hmem r'
        (G.test.input z) hlocalAt'.1
      have hjetChild : ((G.evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value r'
          (G.test.input z) := by
        simpa only [complexIndependentJet] using hlocalAt'.2 []
      rw [hjetChild, hzero]
      simpa using I.coefficientBound_nonneg
  have hlogAtom : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixAtom' : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchildAtom : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  obtain ⟨v, hEvalJet, hEvalAtoms⟩ := terminalFormula_empty_at_atoms (I.evaluation sign) ⟨hz, I.inWindow_of_leftEdge hzleft.le⟩
  have hformula : (I.evaluation sign).jet [] z =
      Complex.exp ((a : ℂ) *
        Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
        ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
    rw [hEvalJet, terminalFormula_eval]
    rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom', hEvalAtoms _ hchildAtom]
    simp [PacketAtom.evaluation]
  have hvalueSum : I.value sign z =
      (I.evaluation sign).jet [] z +
      ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
    have hlogJet : ((G.evaluation ()).logarithm sign p p).jet [] z =
        (G.test.geometry.determination sign p).logarithm p z :=
      G.evaluation () |>.logarithm_identity sign p p z hcontourRoom
    have hfree := (G.test.geometry.determination sign p).free_identity z
      (G.test.geometry.domain_inside sign p hcontourRoom) I.lastFree
    have hdetFree : (G.test.geometry.determination sign p).logarithm p z =
        G.test.path.freeLog z I.lastFree := by
      rw [I.last_free] at hfree
      exact hfree
    have hfreeEq : G.test.path.freeLog z I.lastFree =
        ((G.evaluation ()).logarithm sign p p).jet [] z :=
      hdetFree.symm.trans hlogJet.symm
    have hnormEq : I.normalizer z = Complex.exp ((a : ℂ) *
        Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) := by
      simp [normalizer, hfreeEq]
    simp only [value, hparent, hnormEq]
    rw [hformula]
    ring
  have hbound := I.isolation_nil sign [] G.control.zeroth rfl z hz hzleft
  have hjoinNonneg : 0 ≤ G.test.path.joinCost p z.re :=
    div_nonneg (Real.exp_pos _).le
      (G.test.geometry.rates_positive sign p z.re huStart).le
  have hexpLe : Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (collarSourcePrecisionPos I).le) hjoinNonneg
  have hisoBound : ‖(I.evaluation sign).jet [] z‖ ≤ I.terminalConstant := by
    calc
      ‖(I.evaluation sign).jet [] z‖ ≤ I.terminalConstant *
          Real.exp (-I.sourcePrecision * G.test.path.joinCost p z.re) := hbound
      _ ≤ I.terminalConstant * 1 :=
        mul_le_mul_of_nonneg_left hexpLe (collarTerminalConstantPos I).le
      _ = I.terminalConstant := by ring
  rw [hvalueSum]
  calc
    ‖(I.evaluation sign).jet [] z +
        ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ ≤
        ‖(I.evaluation sign).jet [] z‖ +
        ‖((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z‖ :=
      norm_add_le _ _
    _ ≤ I.terminalConstant + I.coefficientBound := add_le_add hisoBound hchildBound

end TerminalSourceInputs

end Hilbert16.ZeroTargets
