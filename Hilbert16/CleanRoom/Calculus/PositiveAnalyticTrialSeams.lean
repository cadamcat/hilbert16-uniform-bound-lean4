import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.DiscardedFreeJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSplitWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticTrialReads
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Seams from two reads at one input

A window needs an absolute bound on the difference of adjacent zero prefixes. At weight zero both
prefixes are close to the ordinary zero coefficient in every requested jet. On the last fringe the
only comparison is with that coefficient. Source: `04-calculus.tex:197–205,569–605,623–640`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b}

/-- The zero-weight comparison with the ordinary coefficient holds for all requested words.
A discarded derivative vanishes on the raw. A retained free derivative is bounded by the band read. -/
theorem bandRead_close_of_zeroWeight {sign : Bool} {j : Fin m} {mark : Tag} {x : ComplexSpace (n + k)}
    {M ε : ℝ} {logs : Fin k → ℝ} (accuracy : 0 ≤ ε)
    {rep : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) mark x}
    (read : BandRead K R M 0 ε logs rep) (word : List (ComplexDerivativeSlot (n + k)))
    (mem : word ∈ R.derivatives) :
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) x -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) x‖ ≤ ε := by
  rcases ordinary_or_earliestFree (F := F) word with ordinary | ⟨l, first⟩
  · exact read.close word mem ordinary
  · obtain ⟨imaginary, inWord⟩ := first.1
    have vanishes := ordinaryCoefficientExtension_jet_eq_zero_of_free (K.coefficient true 0).value word
      ⟨(Fin.natAdd n l, imaginary), inWord, by simp⟩
    rw [vanishes, Pi.zero_apply, sub_zero]
    rcases lt_or_ge (F.freeNode l) j with discarded | retained
    · rw [complexIndependentJet_discarded_free _ _ _ (K.raw_independent sign ⟨j.castSucc, 0⟩)
        rep.representative word l imaginary inWord discarded rep.contains, norm_zero]
      exact accuracy
    · simpa only [zero_mul, Real.exp_zero, one_mul] using read.free word mem l first retained

/-- Two accurate band reads at the same input give the absolute seam estimate. -/
theorem bandSeam_of_zeroWeightReads {sign : Bool} {j : Fin m} {mark : Bool → Fin m → Tag}
    {x : ComplexSpace (n + k)} {M ε : ℝ} {logs : Fin k → ℝ} (accuracy : 0 ≤ ε)
    {rep : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (mark sign j) x}
    (read : BandRead K R M 0 (ε / 2) logs rep)
    (next : ∀ h : j.val + 1 < m,
      ∃ rep' : RepresentativeAt (K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩)
        (mark sign ⟨j.val + 1, h⟩) x, BandRead K R M 0 (ε / 2) logs rep') :
    BandSeam K R ε mark rep := by
  have half : 0 ≤ ε / 2 := div_nonneg accuracy zero_le_two
  refine ⟨fun h => ?_, fun _ word mem => (bandRead_close_of_zeroWeight half read word mem).trans (by linarith)⟩
  obtain ⟨rep', read'⟩ := next h
  refine ⟨rep', fun word mem => ?_⟩
  let a := complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value rep.representative) x
  let b := complexIndependentJet word
    ((K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).value rep'.representative) x
  let c := complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) x
  have here : ‖a - c‖ ≤ ε / 2 := bandRead_close_of_zeroWeight half read word mem
  have there : ‖c - b‖ ≤ ε / 2 := by
    rw [norm_sub_rev]
    exact bandRead_close_of_zeroWeight half read' word mem
  exact (norm_sub_le_norm_sub_add_norm_sub a c b).trans (by linarith)

/-- The owning fringe is below the side of the next band as well as being in its room. -/
theorem fringe_in_next_usable (T : PacketTest F n b O) {sign : Bool} {j : Fin m} {z : ℂ}
    (h : j.val + 1 < m) (fringe : z ∈ (T.geometry.room sign j).fringe) :
    z ∈ usablePacketBand T sign ⟨j.val + 1, h⟩ := by
  let next := T.geometry.room sign (⟨j.val + 1, h⟩ : Fin m)
  have here := T.geometry.fringe_overlap sign j h fringe
  have start := (T.geometry.common_start sign j).symm.trans_lt fringe.1.1
  have nested := T.geometry.contours_nested sign j h z.re start
  have width := (T.geometry.room sign j).side_positive z.re fringe.1.1
  have order := next.ordered z.re here.1
  have collar := next.collar_positive z.re here.1
  have side := next.side_positive z.re here.1
  refine ⟨here, ?_⟩
  change signedHeight sign z ≤ next.side z.re
  change (T.geometry.room sign j).side z.re + (T.geometry.room sign j).sideWidth z.re <
    next.good z.re - next.collarWidth z.re at nested
  linarith [fringe.2.2, order.2.1]

/-- Separate reads on the usable bands supply both parts of the window read. The trial that reads a point of the
next band need only reach that point as a usable point. -/
theorem windowBandRead_of_plainReads (H : RegularOperation A B) (e : Fin s) (T : PacketTest F n b O)
    {mark : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ} {M : ℝ}
    (usable : z ∈ usablePacketBand T sign j)
    (read : ∀ l : Fin m, z ∈ usablePacketBand T sign l →
      ∃ rep : RepresentativeAt ((A.core e).raw sign ⟨l.castSucc, 0⟩) (mark sign l) (T.input z),
        BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1 / 2)
          (fun q => T.path.referenceLog (F.freeNode q) z.re) rep) :
    WindowBandRead H T R e M mark sign j z := by
  obtain ⟨rep, band⟩ := read j usable
  have nonneg : 0 ≤ min (admissionBall H / 8) 1 :=
    le_min (div_nonneg (admission_spec H).1.le (by norm_num)) zero_le_one
  have larger : min (admissionBall H / 8) 1 / 2 ≤ min (admissionBall H / 8) 1 := by linarith
  refine ⟨rep, ⟨band.ordinary, fun w hw ord => (band.close w hw ord).trans larger,
    fun w hw l first kept => (band.free w hw l first kept).trans larger⟩, fun fringe => ?_⟩
  exact bandSeam_of_zeroWeightReads nonneg band fun h => read ⟨j.val + 1, h⟩ (fringe_in_next_usable T h fringe)

#print axioms bandRead_close_of_zeroWeight
#print axioms bandSeam_of_zeroWeightReads
#print axioms fringe_in_next_usable
#print axioms windowBandRead_of_plainReads

end Hilbert16.CleanRoom.PositiveAnalytic
