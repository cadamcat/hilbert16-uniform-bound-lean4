import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.PreparedData
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootEvaluation
import Hilbert16.RootTargets.RootFormula
/-!
Zero subtrees: the normalization identity of a terminal isolation at a first leaf.
Source: 03-separation.tex:1118–1147,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- Restrict the terminal narrowing far enough to read the first piece
throughout the remaining domain, with the original values and sources.
Source: 03-separation.tex:91–112,1118–1136,1288–1299. -/
theorem exists_terminal_in_window {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero G a}
    (I : TerminalIsolation G a last earlier) :
    ∃ J : TerminalIsolation G a last earlier, ∀ sign z,
      z ∈ terminalCoupledDomain J.narrowing.geometry sign p →
      J.next.test.InWindow J.next.coupled.bounds.threshold z.re := by
  let left := max I.narrowing.geometry.commonStart
    (max I.left (I.next.test.workingAnchor - I.next.request.backstep))
  have hs : I.narrowing.geometry.commonStart ≤ left := le_max_left _ _
  have hl : I.left ≤ left := (le_max_left _ _).trans (le_max_right _ _)
  have hw : I.next.test.workingAnchor - I.next.request.backstep ≤ left :=
    (le_max_right _ _).trans (le_max_right _ _)
  let N := Hilbert16.PackageProofs.TerminalIsolation.terminalTailNarrowing I.narrowing left hs
  have hc (sign : Bool) : terminalCoupledDomain N.geometry sign p =
      terminalCoupledDomain I.narrowing.geometry sign p ∩ {z | left < z.re} :=
    Hilbert16.PackageProofs.TerminalIsolation.terminalTail_domain I.narrowing left hs sign
  have hd (sign : Bool) : terminalCoupledDomain N.geometry sign p ⊆
      terminalCoupledDomain I.narrowing.geometry sign p :=
    fun _ hz => ((hc sign).subset hz).1
  have hcol (sign : Bool) : (N.geometry.room sign p).collar ⊆
      (I.narrowing.geometry.room sign p).collar := fun _ hz =>
    (Hilbert16.PackageProofs.TerminalIsolation.terminalTail_collar I.narrowing left hs sign hz).1
  let J : TerminalIsolation G a last earlier := {
    I with
    narrowing := N
    domain_open := fun sign => by
      rw [hc]
      exact (I.domain_open sign).inter (isOpen_lt continuous_const Complex.continuous_re)
    smooth := fun sign => (I.smooth sign).mono (hd sign)
    overlap := fun z hz => I.overlap ⟨hd true hz.1, hd false hz.2⟩
    left := left
    left_after_start := I.left_after_start.trans_le hl
    ready_forward := fun u hu => I.ready_forward u (hl.trans hu)
    value_preserved := fun sign u hu => I.value_preserved sign u (hl.trans_lt hu)
    ray_covered := fun sign u hu => (hc sign).superset ⟨I.ray_covered sign u (hl.trans_lt hu), hu⟩
    boundary_covered := fun sign u hu => subset_closure
      (Hilbert16.PackageProofs.TerminalIsolation.goodContour_mem_terminalDomain N.geometry sign p hu)
    bounded := fun sign z hz hu => I.bounded sign z (hd sign hz) (hl.trans_lt hu)
    evaluation := fun sign => (I.evaluation sign).restrict (hcol sign)
    isolation := fun sign w h z hz hu => I.isolation sign w h z (hcol sign hz) (hl.trans_lt hu)
    boundary_error := fun sign u hu => I.boundary_error sign u (hl.trans_lt hu)
    exact_defect := fun sign z hz hu => I.exact_defect sign z (hd sign hz) (hl.trans_lt hu) }
  refine ⟨J, ?_⟩
  intro sign z hz
  have hz' : left < z.re := ((hc sign).subset hz).2
  exact ⟨hw.trans hz'.le, I.far.packet_ready () z.re (I.ready_forward _ (hl.trans hz'.le))⟩

/- The first interior piece supplies every factor except the terminal one. -/
theorem terminal_first_leaf_normalization {ν : Retest.FlagExponent m}
    {G : SelectedCoupledPrefix V (packetLastBand C) (exponentCoordinates m ν)}
    {earlier : EarlierTerminalZero G (exponentCoordinates m ν (packetLastBand C))}
    (I : TerminalIsolation G (exponentCoordinates m ν (packetLastBand C))
      (packetLastBand_last C) earlier)
    (win : ∀ sign z, z ∈ terminalCoupledDomain I.narrowing.geometry sign (packetLastBand C) →
      I.next.test.InWindow I.next.coupled.bounds.threshold z.re) :
    ∀ sign z,
      z ∈ coupledInterior I.next.test.geometry sign C.firstBand (packetLastBand C) →
      z ∈ terminalCoupledDomain I.narrowing.geometry sign (packetLastBand C) →
      ∀ (r : RepresentativeAt C.central
        ((I.next.evaluation ()).lift sign C.firstBand) (I.next.test.input z))
        (L : ∀ j, RepresentativeAt (C.logarithm sign C.firstBand j)
          ((I.next.evaluation ()).lift sign C.firstBand) (I.next.test.input z)),
        I.value sign z =
          Complex.exp (∑ j, (exponentCoordinates m ν j : ℂ) * Complex.exp (L j).value) *
            r.value := by
  classical
  intro sign z hzInterior hzTerminal r L
  let p := packetLastBand C
  let ell : Space m := exponentCoordinates m ν
  let label : PacketLabel m :=
    ⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩
  let formula : PacketFormula C :=
    coupledFormula (C := C) sign C.firstBand p ell
  let E := I.next.evaluation ()
  have hp : p.val + 1 = m := by
    dsimp [p]
    exact packetLastBand_last C
  have hfirst_le : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    omega
  have hlabel : label = PacketLabel.root m := by
    dsimp [label]
    exact Hilbert16.RootTargets.zero_band_raw_label C.firstBand_zero ell
  have hzroom : z ∈ (I.next.test.geometry.room sign C.firstBand).domain :=
    hzInterior.1
  have hzcoupled : z ∈ coupledDomain I.next.test.geometry sign p :=
    I.narrowing.coupled_subset sign hzTerminal.1
  have hw := win sign z hzTerminal
  have htop (h : C.firstBand < p) :
      signedHeight sign z < (I.next.test.geometry.room sign C.firstBand).good z.re +
        (I.next.test.geometry.room sign C.firstBand).collarWidth z.re := by
    linarith [hzInterior.2.2 h,
      (I.next.test.geometry.room sign C.firstBand).collar_positive z.re hzroom.1]
  have hside : signedHeight sign z ≤ (I.next.test.geometry.room sign C.firstBand).side z.re := by
    rcases hfirst_le.eq_or_lt with h | h
    · rw [h]
      exact (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _ hzcoupled).le
    · have horder := (I.next.test.geometry.room sign C.firstBand).ordered z.re hzroom.1
      linarith [htop h, horder.2.1,
        (I.next.test.geometry.room sign C.firstBand).side_positive z.re hzroom.1]
  have hraw := (I.next.coupled.packet () sign).piece_domain C.firstBand hfirst_le z
    ⟨⟨hzroom, hside⟩, hw⟩ htop
  have hpiece := (I.next.coupled.packet () sign).interior_identity
    C.firstBand hfirst_le z hzInterior hzcoupled hw
  obtain ⟨W, v, hW, hzW, hAtoms, _hRegular, hJet⟩ :=
    ((I.next.coupled.packet () sign).piece C.firstBand hfirst_le).local_formula z ⟨hzroom, hraw⟩
  have hrawMem : PacketAtom.raw sign label ∈ formula.atoms := by
    simp [formula, label, coupledFormula, PacketFormula.atoms]
  have hlogMem (j : Fin m) :
      PacketAtom.logarithm sign C.firstBand j ∈ formula.atoms := by
    dsimp only [formula]
    rw [Hilbert16.RootTargets.coupledFormula_atoms]
    simp
  obtain ⟨rawRep, rawTag, rawInside, rawEq⟩ := hAtoms (PacketAtom.raw sign label) hrawMem
  have hrawEvalLift : (E.raw sign label).lift = E.lift sign C.firstBand := by
    simpa [E, label] using
      (I.next.evaluation ()).raw_lift sign C.firstBand (prefixCoefficients ell C.firstBand)
  have hrawTag : (C.raw sign label).tag rawRep = E.lift sign C.firstBand := by
    change (C.raw sign label).tag rawRep = (E.raw sign label).lift at rawTag
    exact rawTag.trans hrawEvalLift
  let rawAt : RepresentativeAt (C.raw sign label)
      (E.lift sign C.firstBand) (I.next.test.input z) :=
    ⟨rawRep, rawInside hzW, hrawTag⟩
  have hrootIdentity := C.root_identity sign (E.lift sign C.firstBand)
    (I.next.test.input z)
  rw [← hlabel] at hrootIdentity
  have hrawValue : v (PacketAtom.raw sign label) (I.next.test.input z) = r.value := by
    calc
      v (PacketAtom.raw sign label) (I.next.test.input z) =
          (C.raw sign label).value rawRep (I.next.test.input z) := rawEq hzW
      _ = r.value := hrootIdentity rawAt r
  have hlogValue (j : Fin m) :
      v (PacketAtom.logarithm sign C.firstBand j) (I.next.test.input z) = (L j).value := by
    obtain ⟨logRep, logTag, logInside, logEq⟩ :=
      hAtoms (PacketAtom.logarithm sign C.firstBand j) (hlogMem j)
    have hlogEvalLift : (E.logarithm sign C.firstBand j).lift = E.lift sign C.firstBand :=
      E.logarithm_lift sign C.firstBand j
    have hlogTag : (C.logarithm sign C.firstBand j).tag logRep =
        E.lift sign C.firstBand := by
      change (C.logarithm sign C.firstBand j).tag logRep =
        (E.logarithm sign C.firstBand j).lift at logTag
      exact logTag.trans hlogEvalLift
    have htagOverlap : (C.logarithm sign C.firstBand j).tag logRep =
        (C.logarithm sign C.firstBand j).tag (L j).representative :=
      hlogTag.trans (L j).same_lift.symm
    have hdomBoth : I.next.test.input z ∈
        (C.logarithm sign C.firstBand j).domain logRep ∩
          (C.logarithm sign C.firstBand j).domain (L j).representative :=
      ⟨logInside hzW, (L j).contains⟩
    calc
      v (PacketAtom.logarithm sign C.firstBand j) (I.next.test.input z) =
          (C.logarithm sign C.firstBand j).value logRep (I.next.test.input z) := logEq hzW
      _ = (C.logarithm sign C.firstBand j).value (L j).representative
          (I.next.test.input z) :=
        (C.logarithm sign C.firstBand j).overlap logRep (L j).representative
          htagOverlap hdomBoth
      _ = (L j).value := rfl
  let normTerm : Fin m → ℂ := fun j =>
    (((if C.firstBand ≤ j ∧ j < p then ell j else 0 : ℝ) : ℂ) *
      Complex.exp (L j).value)
  let term : Fin m → ℂ := fun j => (ell j : ℂ) * Complex.exp (L j).value
  have hnormTerm (j : Fin m) : normTerm j = if j = p then 0 else term j := by
    by_cases hj : j = p
    · subst j
      simp [normTerm, p]
    · have hband : C.firstBand ≤ j := by
        change C.firstBand.val ≤ j.val
        rw [C.firstBand_zero]
        omega
      have hlt : j < p := by
        change j.val < p.val
        by_contra hnot
        have hle : p.val ≤ j.val := Nat.le_of_not_gt hnot
        have heq : j.val = p.val := by omega
        exact hj (Fin.ext heq)
      simp [normTerm, term, hj, hband, hlt]
  have hnormSum : (∑ j : Fin m, normTerm j) =
      ∑ j ∈ Finset.univ.erase p, term j := by
    have hnormAtP : normTerm p = 0 := by
      simp [normTerm]
    have hnormRest : (∑ j ∈ Finset.univ.erase p, normTerm j) =
        ∑ j ∈ Finset.univ.erase p, term j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjne : j ≠ p := (Finset.mem_erase.mp hj).1
      rw [hnormTerm j]
      simp [hjne]
    calc
      (∑ j : Fin m, normTerm j) = normTerm p +
          ∑ j ∈ Finset.univ.erase p, normTerm j :=
        (Finset.add_sum_erase Finset.univ normTerm (Finset.mem_univ p)).symm
      _ = ∑ j ∈ Finset.univ.erase p, term j := by
        rw [hnormAtP, hnormRest, zero_add]
  have hsumAll : (∑ j ∈ Finset.univ.erase p, term j) + term p =
      ∑ j : Fin m, term j := by
    exact Finset.sum_erase_add Finset.univ term (Finset.mem_univ p)
  have hsum : (∑ j : Fin m, normTerm j) + term p =
      ∑ j : Fin m, term j := by
    rw [hnormSum]
    exact hsumAll
  have hformulaEval : formula.eval v (I.next.test.input z) =
      v (PacketAtom.raw sign label) (I.next.test.input z) *
        Complex.exp (∑ j : Fin m,
          ((if C.firstBand ≤ j ∧ j < p then ell j else 0 : ℝ) : ℂ) *
            Complex.exp (v (PacketAtom.logarithm sign C.firstBand j)
              (I.next.test.input z))) := by
    calc
      formula.eval v (I.next.test.input z) =
          v (PacketAtom.raw sign label) (I.next.test.input z) *
            (PacketFormula.normalization sign C.firstBand
              (fun j => if C.firstBand ≤ j ∧ j < p then ell j else 0)).eval
                v (I.next.test.input z) := rfl
      _ = _ := by
        rw [Hilbert16.PacketCalculus.normalization_eval]
  have hEvalJet :
      ((I.next.coupled.packet () sign).piece C.firstBand hfirst_le).jet [] z =
        r.value * Complex.exp (∑ j : Fin m, normTerm j) := by
    calc
      _ = formula.eval v (I.next.test.input z) := by
        simpa [complexIndependentJet, formula] using hJet []
      _ = _ := by
        rw [hformulaEval]
        simp [normTerm, hrawValue, hlogValue]
  have hlogFree :
      (I.next.test.geometry.determination sign C.firstBand).logarithm p z =
        I.next.test.path.freeLog z I.lastFree := by
    have hzdet := I.next.test.geometry.domain_inside sign C.firstBand hzroom
    have h := (I.next.test.geometry.determination sign C.firstBand).free_identity
      z hzdet I.lastFree
    rw [I.last_free] at h
    exact h
  have hLLast : (L p).value = I.next.test.path.freeLog z I.lastFree := by
    obtain ⟨W', logRep, _hW', hzW', logTag, hlocal⟩ :=
      (E.logarithm sign C.firstBand p).locally_represented z hzroom
    obtain ⟨logInside', logJet⟩ := hlocal z ⟨hzW', hzroom⟩
    have logLift : (C.logarithm sign C.firstBand p).tag logRep =
        E.lift sign C.firstBand :=
      logTag.trans (E.logarithm_lift sign C.firstBand p)
    let logAt : RepresentativeAt (C.logarithm sign C.firstBand p)
        (E.lift sign C.firstBand) (I.next.test.input z) :=
      ⟨logRep, logInside', logLift⟩
    have hlogJet : (E.logarithm sign C.firstBand p).jet [] z =
        (C.logarithm sign C.firstBand p).value logRep (I.next.test.input z) := by
      simpa [complexIndependentJet] using logJet []
    have hlogOverlap := (C.logarithm sign C.firstBand p).overlap
      logRep (L p).representative (logAt.same_lift.trans (L p).same_lift.symm)
      ⟨logAt.contains, (L p).contains⟩
    calc
      (L p).value = (C.logarithm sign C.firstBand p).value logRep
          (I.next.test.input z) := hlogOverlap.symm
      _ = (E.logarithm sign C.firstBand p).jet [] z := hlogJet.symm
      _ = (I.next.test.geometry.determination sign C.firstBand).logarithm p z :=
        E.logarithm_identity sign C.firstBand p z hzroom
      _ = I.next.test.path.freeLog z I.lastFree := hlogFree
  rw [I.value_formula, I.normalizer_formula, hpiece, hEvalJet, ← hLLast]
  calc
    (r.value * Complex.exp (∑ j : Fin m, normTerm j)) *
        Complex.exp ((ell p : ℂ) * Complex.exp (L p).value) =
      Complex.exp (∑ j : Fin m, normTerm j) *
        Complex.exp ((ell p : ℂ) * Complex.exp (L p).value) * r.value := by ring
    _ = Complex.exp ((∑ j : Fin m, normTerm j) +
          ((ell p : ℂ) * Complex.exp (L p).value)) * r.value := by
      rw [← Complex.exp_add]
    _ = Complex.exp (∑ j : Fin m, term j) * r.value := by rw [hsum]

end Hilbert16.PackageProofs.FirstLeafIsolation
