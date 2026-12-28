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
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.Retest.FormalArray
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
import Hilbert16.ZeroTargets.Pending.TerminalInputsIsolationNil
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
import Hilbert16.ZeroTargets.TerminalSourceInputs
/-!
# The terminal boundary error

At the good contour of the last band past the field's left edge, the normalized value is the terminal
child's ordinary coefficient up to `exp (-precision · V_p)`.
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

/-- The boundary error of the terminal source built from the inputs.
Source: 03-separation.tex:435–500,1065–1147,1226–1238. -/
theorem boundary_error (I : TerminalSourceInputs G a last) (sign : Bool) (u : ℝ)
    (hu : I.fieldLeft < u) :
    ‖I.value sign (atHeight sign u ((I.narrowing.geometry.room sign p).good u)) -
      (C.coefficient sign (Function.update ell p a)).value
        (G.test.ordinary.value (atHeight sign u ((I.narrowing.geometry.room sign p).good u)))‖ ≤
      I.fieldConstant * Real.exp (-I.sourcePrecision * G.test.path.joinCost p u) := by
  have huCommon : G.test.geometry.commonStart < u :=
    (I.commonStart_le_leftEdge.trans I.leftEdge_le_fieldLeft).trans_lt hu
  have huStart : (G.test.geometry.room sign p).start < u := by
    rw [G.test.geometry.common_start]
    exact huCommon
  obtain ⟨hcontourRoom, hheight, hgoodSide⟩ :=
    goodContour_mem_room G.test.geometry sign p huStart
  let z := atHeight sign u ((G.test.geometry.room sign p).good u)
  have hzre : z.re = u := by simp [z, atHeight]
  have hgoodEq : (I.narrowing.geometry.room sign p).good u =
      (G.test.geometry.room sign p).good u := by
    change (terminalNarrowRoom G.test.geometry p sign p).good u = _
    exact congrFun (terminalNarrowRoom_good G.test.geometry p sign p) u
  have hroomN : z ∈ (I.narrowing.geometry.room sign p).domain := by
    change z ∈ (terminalNarrowRoom G.test.geometry p sign p).domain
    rw [terminalNarrowRoom_domain]
    exact hcontourRoom
  have hNpStart : (I.narrowing.geometry.room sign p).start < u := by
    change (terminalNarrowRoom G.test.geometry p sign p).start < u
    rw [terminalNarrowRoom_start, G.test.geometry.common_start]
    exact huCommon
  have hwidth := (I.narrowing.geometry.room sign p).collar_positive u hNpStart
  have hcollar : z ∈ (I.narrowing.geometry.room sign p).collar := by
    refine ⟨hroomN, ?_⟩
    change |signedHeight sign z - (I.narrowing.geometry.room sign p).good z.re| <
      (I.narrowing.geometry.room sign p).collarWidth z.re
    rw [hzre, hheight, hgoodEq]
    simpa using hwidth
  have hcoupledOld : z ∈ coupledDomain G.test.geometry sign p := by
    refine ⟨p, le_rfl, hcontourRoom, ?_⟩
    have hnot : ¬ p < p := lt_irrefl p
    rw [if_neg hnot]
    rw [hheight, hzre]
    exact hgoodSide
  have hinterior : z ∈ coupledInterior G.test.geometry sign p p :=
    goodContour_mem_terminalInterior G.test.geometry sign p huStart
  have hzleft : I.leftEdge < z.re := by
    have hleft : I.leftEdge < u := I.leftEdge_le_fieldLeft.trans_lt hu
    simpa [hzre] using hleft
  let piece := (G.coupled.packet () sign).piece p le_rfl
  obtain ⟨vPiece, hpiece, hatomPiece⟩ :=
    terminalFormula_empty_at_atoms piece ⟨hcontourRoom, I.prefix_domain hcollar hzleft⟩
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
  have hlogJet : ((G.evaluation ()).logarithm sign p p).jet [] z =
      (G.test.geometry.determination sign p).logarithm p z :=
    G.evaluation () |>.logarithm_identity sign p p z hcontourRoom
  have hfree := (G.test.geometry.determination sign p).free_identity z
    (G.test.geometry.domain_inside sign p hcontourRoom) I.lastFree
  have hdetFree : (G.test.geometry.determination sign p).logarithm p z =
      G.test.path.freeLog z I.lastFree := by
    simpa only [I.last_free] using hfree
  have hfreeEq : G.test.path.freeLog z I.lastFree =
      ((G.evaluation ()).logarithm sign p p).jet [] z :=
    hdetFree.symm.trans hlogJet.symm
  have hnormEq : I.normalizer z = Complex.exp ((a : ℂ) *
      Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) := by
    simp [normalizer, hfreeEq]
  have hlogAtom : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefixAtom' : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchildAtom : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  obtain ⟨v, hEvalJet, hEvalAtoms⟩ :=
    terminalFormula_empty_at_atoms (I.evaluation sign) ⟨hcollar, I.inWindow_of_leftEdge hzleft.le⟩
  have hformula : (I.evaluation sign).jet [] z =
      Complex.exp ((a : ℂ) * Complex.exp (((G.evaluation ()).logarithm sign p p).jet [] z)) *
        ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
    rw [hEvalJet, terminalFormula_eval]
    rw [hEvalAtoms _ hlogAtom, hEvalAtoms _ hprefixAtom', hEvalAtoms _ hchildAtom]
    simp [PacketAtom.evaluation]
  let nu : Space m := Function.update ell p a
  have hchildDomain : z ∈ (G.evaluation ()).domain sign (PacketLabel.leaf m nu) := by
    have h := (I.evaluation sign).atom_domains
      (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) hchildAtom ⟨hcollar, I.inWindow_of_leftEdge hzleft.le⟩
    have hchildDomain' : z ∈ (G.evaluation ()).domain sign
        (PacketLabel.child p (prefixCoefficients ell p) a) := by
      simpa only [PacketAtom.domain] using h
    simpa only [terminalChildLabel_eq_leaf p last ell a] using hchildDomain'
  obtain ⟨W, r, _, hzW, htag, hlocal⟩ :=
    ((G.evaluation ()).raw sign (PacketLabel.leaf m nu)).locally_represented z hchildDomain
  have hlocalAt := hlocal z ⟨hzW, hchildDomain⟩
  have hrawDomain : G.test.input z ∈ (C.raw sign (PacketLabel.leaf m nu)).domain r :=
    hlocalAt.1
  have hrawJet : ((G.evaluation ()).raw sign (PacketLabel.leaf m nu)).jet [] z =
      (C.raw sign (PacketLabel.leaf m nu)).value r (G.test.input z) := by
    simpa only [complexIndependentJet] using hlocalAt.2 []
  have hordinary := (G.test.room_ordinary_range hcontourRoom).2
  have hcoeffDomain : G.test.ordinary.value z ∈ (C.coefficient sign nu).domain :=
    I.coefficient_room sign hordinary
  have hcoeffInput : (fun j : Fin n => (G.test.input z) (Fin.castAdd k j)) ∈
      (C.coefficient sign nu).domain := by
    simpa [PacketTest.input] using hcoeffDomain
  have hterminal := C.terminal_identity sign nu r (G.test.input z) hrawDomain hcoeffInput
  have hterminal' : (C.raw sign (PacketLabel.leaf m nu)).value r (G.test.input z) =
      (C.coefficient sign nu).value (G.test.ordinary.value z) := by
    simpa [PacketTest.input] using hterminal
  have hchildCoefficient :
      ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
        (C.coefficient sign nu).value (G.test.ordinary.value z) := by
    rw [terminalChildLabel_eq_leaf p last ell a]
    exact hrawJet.trans hterminal'
  have hvalueDifference : I.value sign z - (C.coefficient sign nu).value
      (G.test.ordinary.value z) = (I.evaluation sign).jet [] z := by
    calc
      I.value sign z - (C.coefficient sign nu).value (G.test.ordinary.value z) =
          ((G.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z *
            Complex.exp ((a : ℂ) * Complex.exp
              (((G.evaluation ()).logarithm sign p p).jet [] z)) -
            ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
              simp [value, hparent, hnormEq]
              rw [hchildCoefficient]
      _ = (I.evaluation sign).jet [] z := by
        rw [hformula]
        all_goals ring
  have hbound := I.isolation_nil sign [] G.control.zeroth rfl z hcollar hzleft
  have hbound' : ‖(I.evaluation sign).jet [] z‖ ≤
      I.terminalConstant *
        Real.exp (-I.sourcePrecision * G.test.path.joinCost p u) := by
    simpa [hzre] using hbound
  have hresult : ‖I.value sign z - (C.coefficient sign nu).value
      (G.test.ordinary.value z)‖ ≤ I.terminalConstant *
        Real.exp (-I.sourcePrecision * G.test.path.joinCost p u) := by
    rw [hvalueDifference]
    exact hbound'
  have hpoint : z = atHeight sign u ((I.narrowing.geometry.room sign p).good u) := by
    simp [z, hgoodEq]
  have hresult' := hresult.trans (mul_le_mul_of_nonneg_right
    I.terminalConstant_le_fieldConstant (Real.exp_pos _).le)
  simpa [hpoint, nu] using hresult'

end TerminalSourceInputs

end Hilbert16.ZeroTargets
