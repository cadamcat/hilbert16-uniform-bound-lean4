import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.Pending.ProjectOrdinaryDeriv
import Hilbert16.OrdinaryProducers.Pending.ProjectOrdinaryDrift
import Hilbert16.OrdinaryProducers.Pending.PushedFamilyResponse
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Old estimates along the ordinary zero section

A controlled family of the pulled-back working request pushes to a controlled
family of the old working request, with the same numerical comparisons. The
old packet data therefore returns a response for the pushed evaluations.
Cutoff regions do not travel with that response: the inserted ordinary
coordinate is invisible to the lower jet, and a source supported only by
that coordinate misses every lower region. The same vanishing holds for any
evaluation whose one-slot cutoff jets are zero: above the earlier collars
every decomposition has defect zero, so a nonzero defect admits none.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- Drop the last real ordinary coordinate. -/
def realOrdinaryProjection (n : ℕ) : Space (n + 1) →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun j : Fin n => ContinuousLinearMap.proj j.castSucc

theorem realOrdinaryProjection_apply (n : ℕ) (x : Space (n + 1)) (j : Fin n) :
    realOrdinaryProjection n x j = x j.castSucc := rfl

theorem realOrdinaryProjection_zero (n : ℕ) : realOrdinaryProjection n 0 = 0 := by
  ext j
  rw [realOrdinaryProjection_apply, Pi.zero_apply, Pi.zero_apply]

/-- Pushing a family does not change the comparisons it covers. -/
theorem pushControlledTests_covers {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι)
    (expressions : List (RateExpression m)) (h : A.Covers expressions) :
    (pushControlledTests A).Covers expressions := h

/-- A test with the same ordinary value as a pushed section test lies on
the zero section. -/
theorem sameInputs_section_value {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F n (0 : Space n) (pullbackPacketRequest W))
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (h : (sectionPacketTest T).SameInputs U) (z : ℂ) :
    U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)) := by
  rcases h with ⟨_, _, _, _, _, hval⟩
  have hord : (sectionPacketTest T).ordinary.value z =
      complexOrdinarySection n (T.ordinary.value z) := by
    have hdef : (sectionPacketTest T).ordinary.value z =
        (thickenOrdinaryTest T.ordinary).value z := rfl
    rw [hdef, thickenOrdinaryTest_value]
  calc
    U.ordinary.value z = (sectionPacketTest T).ordinary.value z := (congrFun hval z).symm
    _ = complexOrdinarySection n (T.ordinary.value z) := hord
    _ = complexOrdinarySection n (complexOrdinaryProjection n
        (complexOrdinarySection n (T.ordinary.value z))) := by
      rw [complexOrdinaryProjection_section]
    _ = complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)) := by
      rw [← hord, congrFun hval z]

/-- The input of a test on the zero section is the zero section of the
projected test's input. -/
theorem projectPacketTest_input {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (hsec : ∀ z, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (z : ℂ) :
    U.input z = complexZeroSection n k ((projectPacketTest U hsec).input z) := by
  let L := projectPacketTest U hsec
  have hval : (thickenPacketTest L).ordinary.value z = U.ordinary.value z := by
    have hdef : (thickenPacketTest L).ordinary.value z =
        (thickenOrdinaryTest L.ordinary).value z := rfl
    rw [hdef, thickenOrdinaryTest_value]
    have hord : L.ordinary = projectOrdinaryTest U.ordinary := rfl
    rw [hord]
    have hproj : (projectOrdinaryTest U.ordinary).value z =
        complexOrdinaryProjection n (U.ordinary.value z) := rfl
    rw [hproj, ← hsec z]
  have hfree : (thickenPacketTest L).path.freeLog = U.path.freeLog := by
    have hpath : (thickenPacketTest L).path = L.path := rfl
    rw [hpath]
    have hL : L.path = U.path := rfl
    rw [hL]
  have hin : U.input z = (thickenPacketTest L).input z := by
    simp [PacketTest.input, hval, hfree]
  exact hin.trans (thickenPacketTest_input L z)

/-- An old evaluation of a test on the zero section pulls back to the
projected test on `pullbackCore`. -/
def projectPacketEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (hsec : ∀ z, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) :
    PacketEvaluation (pullbackCore C) (projectPacketTest U hsec) where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α :=
    sectionLiftedEvaluation (funext (projectPacketTest_input U hsec)) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α hmem => E.requested_band sign j α hmem
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := by
    intro sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_lift sign j α
  background sign j l :=
    sectionLiftedEvaluation (funext (projectPacketTest_input U hsec)) (E.background sign j l)
  logarithm sign j l :=
    sectionLiftedEvaluation (funext (projectPacketTest_input U hsec)) (E.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    exact (sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
      (E.background sign j l) [] z).trans (E.background_identity sign j l z hz)
  logarithm_identity := by
    intro sign j l z hz
    exact (sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
      (E.logarithm sign j l) [] z).trans (E.logarithm_identity sign j l z hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    sectionLiftedEvaluation (funext (projectPacketTest_input U hsec)) (E.backgroundRaw l sign α)
  backgroundRaw_lift := by
    intro l sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_lift l sign j α
  terminalLift := E.terminalLift
  raw_terminal_lift := by
    intro sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_terminal_lift sign ν
  backgroundRaw_terminal_lift := by
    intro l sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_terminal_lift l sign ν
  background_zero_prefix := by
    intro l sign j
    simpa [projectPacketTest] using E.background_zero_prefix l sign j
  background_zero_value := by
    intro l sign j word z hz
    exact (sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
      (E.backgroundRaw l sign ⟨j.castSucc, 0⟩) word z).trans
      ((E.background_zero_value l sign j (word.map (embedZeroSectionSlot n k)) z hz).trans
        (sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
          (E.background sign j l) word z).symm)
  requested_domains := fun u hu => E.requested_domains u hu
  cutoffDomain := E.cutoffDomain
  cutoff c :=
    sectionLiftedEvaluation (funext (projectPacketTest_input U hsec)) (E.cutoff c)

/-- Project one response test that shares its ordinary value with a pushed test. -/
def projectResponseTest {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F n (0 : Space n) (pullbackPacketRequest W))
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (h : (sectionPacketTest T).SameInputs U) :
    PacketTest F n (0 : Space n) (pullbackPacketRequest W) :=
  projectPacketTest U (fun z => sameInputs_section_value T U h z)

/-- The projected response test keeps the lower seed's free path and ordinary value. -/
theorem projectResponse_sameInputs {m : ℕ} {F : FlagSignature m k}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (T : PacketTest F n (0 : Space n) (pullbackPacketRequest W))
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (h : (sectionPacketTest T).SameInputs U) :
    T.SameInputs (projectResponseTest T U h) := by
  have ⟨hfree, href, hback, huncap, hanchor, hval⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL : (sectionPacketTest T).path.freeLog = T.path.freeLog := rfl
    have hR : (projectResponseTest T U h).path.freeLog = U.path.freeLog := rfl
    exact hL.symm.trans (hfree.trans hR.symm)
  · have hL : (sectionPacketTest T).path.referenceLog = T.path.referenceLog := rfl
    have hR : (projectResponseTest T U h).path.referenceLog = U.path.referenceLog := rfl
    exact hL.symm.trans (href.trans hR.symm)
  · have hL : (sectionPacketTest T).path.referenceBackground = T.path.referenceBackground := rfl
    have hR : (projectResponseTest T U h).path.referenceBackground = U.path.referenceBackground := rfl
    exact hL.symm.trans (hback.trans hR.symm)
  · have hL : (sectionPacketTest T).path.uncappedAnchor = T.path.uncappedAnchor := rfl
    have hR : (projectResponseTest T U h).path.uncappedAnchor = U.path.uncappedAnchor := rfl
    exact hL.symm.trans (huncap.trans hR.symm)
  · have hL : (sectionPacketTest T).path.anchor = T.path.anchor := rfl
    have hR : (projectResponseTest T U h).path.anchor = U.path.anchor := rfl
    exact hL.symm.trans (hanchor.trans hR.symm)
  · funext z
    have hsec : (sectionPacketTest T).ordinary.value z =
        complexOrdinarySection n (T.ordinary.value z) := by
      have hdef : (sectionPacketTest T).ordinary.value z =
          (thickenOrdinaryTest T.ordinary).value z := rfl
      rw [hdef, thickenOrdinaryTest_value]
    have hproj : (projectResponseTest T U h).ordinary.value z =
        complexOrdinaryProjection n (U.ordinary.value z) := by
      have hord : (projectResponseTest T U h).ordinary = projectOrdinaryTest U.ordinary := rfl
      rw [hord]
      have hv : (projectOrdinaryTest U.ordinary).value z =
          complexOrdinaryProjection n (U.ordinary.value z) := rfl
      exact hv
    have hjoin : complexOrdinarySection n (T.ordinary.value z) = U.ordinary.value z :=
      hsec.symm.trans (congrFun hval z)
    calc
      T.ordinary.value z =
          complexOrdinaryProjection n (complexOrdinarySection n (T.ordinary.value z)) :=
        (complexOrdinaryProjection_section n (T.ordinary.value z)).symm
      _ = complexOrdinaryProjection n (U.ordinary.value z) := congrArg _ hjoin
      _ = (projectResponseTest T U h).ordinary.value z := hproj.symm

/-- The response family projects to a controlled family of the pulled-back request.
Paths, thresholds and angular geometry are copied. Each ordinary jet bound is
the bound already known for the retained coordinate. -/
def projectControlledTests {m : ℕ} {F : FlagSignature m k} {ι : Type}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι)
    (B : ControlledPacketTests F (0 : Space (n + 1)) W ι)
    (hsame : ∀ i, (sectionPacketTest (A.test i)).SameInputs (B.test i)) :
    ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι where
  test i := projectResponseTest (A.test i) (B.test i) (hsame i)
  ordinary_forward_strip := B.ordinary_forward_strip
  ordinary_room_width := B.ordinary_room_width
  anchorFloor := B.anchorFloor
  anchor_floor := B.anchor_floor
  startFloor := B.startFloor
  start_floor := B.start_floor
  polylogBound := B.polylogBound
  polylog_bound := B.polylog_bound
  bufferBound := B.bufferBound
  buffer_bound := B.buffer_bound
  free_rules := B.free_rules
  cap_control := B.cap_control
  commonBound := B.commonBound
  commonBound_positive := B.commonBound_positive
  smallJets := B.smallJets
  threshold := B.threshold
  logarithm_comparisons := B.logarithm_comparisons
  speed_comparisons := B.speed_comparisons
  gap_comparisons := B.gap_comparisons
  speed_gap_comparisons := B.speed_gap_comparisons
  comparisons_diverge := by
    intro i e he
    have hpath : (projectResponseTest (A.test i) (B.test i) (hsame i)).path =
        (B.test i).path := rfl
    rw [hpath]
    exact B.comparisons_diverge i e he
  ordinary_jet_bound := by
    intro i j a ha u hu
    have huU : (u : ℂ) ∈ (B.test i).ordinary.domain := by
      simpa [projectResponseTest, projectPacketTest, projectOrdinaryTest] using hu
    have hfun :
        (fun v =>
          ((projectResponseTest (A.test i) (B.test i) (hsame i)).ordinary.real_reference v j : ℂ)) =
          fun v => ((B.test i).ordinary.real_reference v j.castSucc : ℂ) := by
      funext v
      rfl
    rw [hfun]
    exact B.ordinary_jet_bound i j.castSucc a ha u huU
  positive_jet_small := by
    intro L i j a ha hN u hu
    have huU : (u : ℂ) ∈ (B.test i).ordinary.domain := by
      simpa [projectResponseTest, projectPacketTest, projectOrdinaryTest] using hu
    have hfun :
        (fun v =>
          ((projectResponseTest (A.test i) (B.test i) (hsame i)).ordinary.real_reference v j : ℂ)) =
          fun v => ((B.test i).ordinary.real_reference v j.castSucc : ℂ) := by
      funext v
      rfl
    rw [hfun]
    exact B.positive_jet_small L i j.castSucc a ha hN u huU
  backgroundControl := B.backgroundControl
  background_domain := by
    intro i sign j l
    have hgeom : (projectResponseTest (A.test i) (B.test i) (hsame i)).geometry =
        (B.test i).geometry := rfl
    rw [hgeom]
    exact B.background_domain i sign j l
  background_value := by
    intro i sign j l
    have hgeom : (projectResponseTest (A.test i) (B.test i) (hsame i)).geometry =
        (B.test i).geometry := rfl
    rw [hgeom]
    exact B.background_value i sign j l
  background_reference := by
    intro i sign j l u
    have hpath : (projectResponseTest (A.test i) (B.test i) (hsame i)).path =
        (B.test i).path := rfl
    rw [hpath]
    exact B.background_reference i sign j l u
  background_bound := B.background_bound
  geometry_bound := by
    intro i
    have hgeom : (projectResponseTest (A.test i) (B.test i) (hsame i)).geometry =
        (B.test i).geometry := rfl
    rw [hgeom]
    exact B.geometry_bound i
  geometry_error := B.geometry_error
  geometry_error_bound := by
    intro i u
    have hgeom : (projectResponseTest (A.test i) (B.test i) (hsame i)).geometry =
        (B.test i).geometry := rfl
    rw [hgeom]
    exact B.geometry_error_bound i u
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le B.ordinary_room_growth _ B.threshold id B.bufferBound
      B.buffer_bound 1 0 zero_le_one le_rfl (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => le_add_of_le_of_nonneg
        ((projectOrdinaryTest_deriv_le (B.test i).ordinary z
          ((B.test i).room_ordinary_range hz).1).trans (one_mul _).symm.le) le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le B.ordinary_room_drift _ id 1 zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (projectOrdinaryTest_drift_le (B.test i).ordinary z z.re).trans
        (one_mul _).symm.le) (fun _ => le_rfl)
  ordinary_derivative_taylor := B.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl
    (fun _ j => Or.inl ⟨j.castSucc, rfl, rfl⟩)
  individual_return := by
    intro W hW hb i
    have hpre : IsOpen (realOrdinaryProjection n ⁻¹' W) :=
      hW.preimage (realOrdinaryProjection n).continuous
    have h0 : (0 : Space (n + 1)) ∈ realOrdinaryProjection n ⁻¹' W := by
      rw [Set.mem_preimage, realOrdinaryProjection_zero]
      exact hb
    obtain ⟨start, hstart⟩ := B.individual_return _ hpre h0 i
    refine ⟨start, ?_⟩
    intro u hu
    have href : (projectResponseTest (A.test i) (B.test i) (hsame i)).ordinary.real_reference u =
        realOrdinaryProjection n ((B.test i).ordinary.real_reference u) := by
      funext j
      have hcomp :
          (projectResponseTest (A.test i) (B.test i) (hsame i)).ordinary.real_reference u j =
            (B.test i).ordinary.real_reference u j.castSucc := rfl
      exact hcomp.trans
        (realOrdinaryProjection_apply n ((B.test i).ordinary.real_reference u) j).symm
    rw [href]
    exact hstart u hu

/-- Read an old packet atom on the pulled-back core. The cutoff index is shared. -/
def pullbackAtom {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} :
    PacketAtom C → PacketAtom (pullbackCore C)
  | .raw sign α => .raw sign α
  | .backgroundRaw node sign α => .backgroundRaw node sign α
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

/-- The pulled atom is the linear pullback of the old atom along the zero section. -/
theorem pullbackAtom_function {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0} (a : PacketAtom C) :
    (pullbackAtom a).function =
      a.function.linearPullback (complexZeroSection n k) := by
  cases a with
  | raw sign α =>
    exact pullbackAtlas_raw C.toPacketAtlas sign α
  | backgroundRaw node sign α =>
    exact pullbackAtlas_raw (C.backgroundAtlas node) sign α
  | background sign band node =>
    rfl
  | logarithm sign band node =>
    rfl
  | cutoff c =>
    rfl

/-- A jet of the pulled atom is the old jet of the embedded word. -/
theorem pullbackAtom_jet {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (hsec : ∀ z, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (a : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((pullbackAtom a).evaluation (projectPacketEvaluation U hsec E)).jet word z =
      (a.evaluation E).jet (word.map (embedZeroSectionSlot n k)) z := by
  cases a <;> rfl

/-- Read a lower defect direction in the old ambient space. -/
def embedDefectDirection (n k : ℕ) :
    DefectDirection (n + k) → DefectDirection ((n + 1) + k)
  | .independent j => .independent (embedZeroSectionIndex n k j)
  | .path => .path

/-- A pulled defect is the old defect of the embedded word and direction. -/
theorem pullback_liftedDefect {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    (U : PacketTest F (n + 1) (0 : Space (n + 1)) W)
    (hsec : ∀ z, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (a : PacketAtom C)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) :
    liftedDefect ((pullbackAtom a).evaluation (projectPacketEvaluation U hsec E))
        word direction z =
      liftedDefect (a.evaluation E) (word.map (embedZeroSectionSlot n k))
        (embedDefectDirection n k direction) z := by
  cases direction with
  | independent j =>
    have hT : ((pullbackAtom a).evaluation (projectPacketEvaluation U hsec E)).jet
          ((j, true) :: word) z =
        (a.evaluation E).jet
          ((embedZeroSectionIndex n k j, true) :: word.map (embedZeroSectionSlot n k)) z :=
      (pullbackAtom_jet U hsec E a ((j, true) :: word) z).trans
        (congrArg (fun w => (a.evaluation E).jet w z)
          (show ((j, true) :: word).map (embedZeroSectionSlot n k) =
            (embedZeroSectionIndex n k j, true) :: word.map (embedZeroSectionSlot n k) from rfl))
    have hF : ((pullbackAtom a).evaluation (projectPacketEvaluation U hsec E)).jet
          ((j, false) :: word) z =
        (a.evaluation E).jet
          ((embedZeroSectionIndex n k j, false) :: word.map (embedZeroSectionSlot n k)) z :=
      (pullbackAtom_jet U hsec E a ((j, false) :: word) z).trans
        (congrArg (fun w => (a.evaluation E).jet w z)
          (show ((j, false) :: word).map (embedZeroSectionSlot n k) =
            (embedZeroSectionIndex n k j, false) :: word.map (embedZeroSectionSlot n k) from rfl))
    simp only [liftedDefect, embedDefectDirection]
    rw [hT, hF]
  | path =>
    have hjet : ((pullbackAtom a).evaluation (projectPacketEvaluation U hsec E)).jet word =
        (a.evaluation E).jet (word.map (embedZeroSectionSlot n k)) := by
      funext w
      exact pullbackAtom_jet U hsec E a word w
    simp only [liftedDefect, embedDefectDirection]
    rw [hjet]

/-- The ordinary coordinate inserted by the zero section. -/
def insertedZeroSectionIndex (n k : ℕ) : Fin ((n + 1) + k) :=
  Fin.castAdd k (Fin.last n)

/-- The zero section misses the inserted ordinary coordinate. -/
theorem embedZeroSectionIndex_ne_inserted (n k : ℕ) (j : Fin (n + k)) :
    embedZeroSectionIndex n k j ≠ insertedZeroSectionIndex n k := by
  cases j using Fin.addCases with
  | left i =>
    rw [embedZeroSectionIndex_ordinary, insertedZeroSectionIndex]
    intro h
    have hv := congrArg Fin.val h
    simp [Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at hv
    omega
  | right i =>
    rw [embedZeroSectionIndex_free, insertedZeroSectionIndex]
    intro h
    have hv := congrArg Fin.val h
    simp [Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at hv
    omega

/-- Real part of the inserted ordinary coordinate, as a complex value. -/
def insertedRealPartCLM (n k : ℕ) : ComplexSpace ((n + 1) + k) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((Complex.reCLM : ℂ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (insertedZeroSectionIndex n k)))

def insertedRealPart (n k : ℕ) : ComplexSpace ((n + 1) + k) → ℂ :=
  insertedRealPartCLM n k

/-- A real cutoff value in `(0, 1)` near the zero section, with the same
inserted derivative as one quarter of the inserted real part. -/
def insertedCutoffValue (n k : ℕ) (x : ComplexSpace ((n + 1) + k)) : ℂ :=
  (1 / 2 : ℂ) + (1 / 4 : ℂ) * insertedRealPart n k x

theorem insertedCutoffValue_bounds {n k : ℕ} {x : ComplexSpace ((n + 1) + k)}
    (hx : |(x (insertedZeroSectionIndex n k)).re| < 1) :
    (insertedCutoffValue n k x).im = 0 ∧
      0 ≤ (insertedCutoffValue n k x).re ∧
      (insertedCutoffValue n k x).re ≤ 1 := by
  have hre : (insertedCutoffValue n k x).re =
      (2 + (x (insertedZeroSectionIndex n k)).re) / 4 := by
    simp [insertedCutoffValue, insertedRealPart, insertedRealPartCLM,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.reCLM_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
    ring
  have him : (insertedCutoffValue n k x).im = 0 := by
    simp [insertedCutoffValue, insertedRealPart, insertedRealPartCLM,
      Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.reCLM_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  have habs : -1 < (x (insertedZeroSectionIndex n k)).re ∧
      (x (insertedZeroSectionIndex n k)).re < 1 := abs_lt.mp hx
  refine ⟨him, ?_, ?_⟩
  · rw [hre]
    linarith
  · rw [hre]
    linarith

theorem insertedRealPart_slot_jet (n k : ℕ) (j : Fin ((n + 1) + k)) (imag : Bool)
    (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [(j, imag)] (insertedRealPart n k) x =
      if j = insertedZeroSectionIndex n k ∧ imag = false then 1 else 0 := by
  simp only [complexIndependentJet, insertedRealPart, ContinuousLinearMap.fderiv,
    insertedRealPartCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.reCLM_apply, Complex.ofRealCLM_apply]
  by_cases hj : j = insertedZeroSectionIndex n k
  · subst hj
    cases imag
    · simp [Pi.single_eq_same, insertedZeroSectionIndex]
    · simp [Pi.single_eq_same, Complex.I_re, insertedZeroSectionIndex]
  · simp [hj, Complex.zero_re, Complex.ofReal_zero]

theorem insertedRealPart_inserted_jet (n k : ℕ) (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [(insertedZeroSectionIndex n k, false)]
      (insertedRealPart n k) x = 1 := by
  simp [insertedRealPart_slot_jet]

theorem insertedRealPart_embedded_jet (n k : ℕ) (slot : ComplexDerivativeSlot (n + k))
    (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [embedZeroSectionSlot n k slot] (insertedRealPart n k) x = 0 := by
  rw [insertedRealPart_slot_jet]
  have hne : embedZeroSectionIndex n k slot.1 ≠ insertedZeroSectionIndex n k :=
    embedZeroSectionIndex_ne_inserted n k slot.1
  simp [embedZeroSectionSlot, hne]

theorem insertedCutoffValue_fderiv (n k : ℕ) (x : ComplexSpace ((n + 1) + k)) :
    fderiv ℝ (insertedCutoffValue n k) x =
      (1 / 4 : ℂ) • insertedRealPartCLM n k := by
  have hlin : HasFDerivAt (insertedRealPart n k) (insertedRealPartCLM n k) x := by
    simpa [insertedRealPart] using (insertedRealPartCLM n k).hasFDerivAt
  have hmul : HasFDerivAt (fun y => (1 / 4 : ℂ) * insertedRealPart n k y)
      ((1 / 4 : ℂ) • insertedRealPartCLM n k) x :=
    hlin.const_mul (1 / 4 : ℂ)
  have hadd : HasFDerivAt (fun y => (1 / 2 : ℂ) + (1 / 4 : ℂ) * insertedRealPart n k y)
      ((1 / 4 : ℂ) • insertedRealPartCLM n k) x :=
    hmul.const_add (1 / 2 : ℂ)
  change fderiv ℝ (fun y => (1 / 2 : ℂ) + (1 / 4 : ℂ) * insertedRealPart n k y) x = _
  exact hadd.fderiv

theorem insertedCutoffValue_slot_jet (n k : ℕ) (j : Fin ((n + 1) + k)) (imag : Bool)
    (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [(j, imag)] (insertedCutoffValue n k) x =
      (1 / 4 : ℂ) * complexIndependentJet [(j, imag)] (insertedRealPart n k) x := by
  simp only [complexIndependentJet]
  rw [insertedCutoffValue_fderiv]
  have hf : fderiv ℝ (insertedRealPart n k) x = insertedRealPartCLM n k := by
    simp only [insertedRealPart]
    exact (insertedRealPartCLM n k).hasFDerivAt.fderiv
  rw [hf]
  simp [smul_apply, smul_eq_mul]

theorem insertedCutoffValue_inserted_jet (n k : ℕ)
    (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [(insertedZeroSectionIndex n k, false)]
      (insertedCutoffValue n k) x = 1 / 4 := by
  rw [insertedCutoffValue_slot_jet, insertedRealPart_inserted_jet]
  simp

theorem insertedCutoffValue_embedded_jet (n k : ℕ)
    (slot : ComplexDerivativeSlot (n + k)) (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [embedZeroSectionSlot n k slot]
      (insertedCutoffValue n k) x = 0 := by
  rw [insertedCutoffValue_slot_jet, insertedRealPart_embedded_jet]
  simp

/-- Imaginary part of one embedded coordinate. Its antiholomorphic defect in
that coordinate is `1`, and the inserted coordinate does not appear. -/
def embeddedImagPartCLM (n k : ℕ) (j : Fin (n + k)) :
    ComplexSpace ((n + 1) + k) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((Complex.imCLM : ℂ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (embedZeroSectionIndex n k j)))

def embeddedImagPart (n k : ℕ) (j : Fin (n + k)) :
    ComplexSpace ((n + 1) + k) → ℂ :=
  embeddedImagPartCLM n k j

theorem embeddedImagPart_slot_jet (n k : ℕ) (j : Fin (n + k))
    (i : Fin ((n + 1) + k)) (imag : Bool) (x : ComplexSpace ((n + 1) + k)) :
    complexIndependentJet [(i, imag)] (embeddedImagPart n k j) x =
      if i = embedZeroSectionIndex n k j ∧ imag = true then 1 else 0 := by
  simp only [complexIndependentJet, embeddedImagPart, ContinuousLinearMap.fderiv,
    embeddedImagPartCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Complex.imCLM_apply, Complex.ofRealCLM_apply]
  by_cases hi : i = embedZeroSectionIndex n k j
  · subst hi
    cases imag
    · simp [Pi.single_eq_same, Complex.one_im]
    · simp [Pi.single_eq_same, Complex.I_im]
  · simp [hi, Complex.zero_im, Complex.ofReal_zero]

theorem embeddedImagPart_defect (n k : ℕ) (j : Fin (n + k))
    (x : ComplexSpace ((n + 1) + k)) :
    inputDefect (embedZeroSectionIndex n k j) (embeddedImagPart n k j) x = 1 := by
  simp only [inputDefect, embeddedImagPart_slot_jet]
  simp

/-- A projected cutoff jet is the old jet of the embedded word. -/
theorem projectPacketEvaluation_cutoff_jet {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (c : C.Cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((projectPacketEvaluation U hsec E).cutoff c).jet word z =
      (E.cutoff c).jet (word.map (embedZeroSectionSlot n k)) z :=
  sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec)) (E.cutoff c) word z

theorem projected_cutoff_region_iff {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) {j : Fin m} (c : C.Cutoff) (node : Fin m)
    (earlier : node < j) (dependent : node ∉ Set.range F.freeNode)
    (child_later : ∀ l, l < j → F.coefficient node l = 0)
    (cosineNode : Option (Fin m)) (later : ∀ l, cosineNode = some l → j ≤ l)
    (sign : Bool) (z : ℂ) :
    z ∈ SourceMechanism.region (projectPacketEvaluation U hsec E) sign
        (SourceMechanism.cutoff c node earlier dependent child_later cosineNode later :
          SourceMechanism (pullbackCore C) j) ↔
      z ∈ E.cutoffDomain c ∧ ∃ slot : ComplexDerivativeSlot (n + k),
        (E.cutoff c).jet [embedZeroSectionSlot n k slot] z ≠ 0 := by
  simp only [SourceMechanism.region]
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    obtain ⟨slot, hslot⟩ := hz.2
    refine ⟨slot, ?_⟩
    have hjet := projectPacketEvaluation_cutoff_jet hsec E c [slot] z
    have hmap : ([slot].map (embedZeroSectionSlot n k)) =
        [embedZeroSectionSlot n k slot] := rfl
    rw [hmap] at hjet
    exact hjet.trans_ne hslot
  · intro hz
    refine ⟨hz.1, ?_⟩
    obtain ⟨slot, hslot⟩ := hz.2
    refine ⟨slot, ?_⟩
    have hjet := projectPacketEvaluation_cutoff_jet hsec E c [slot] z
    have hmap : ([slot].map (embedZeroSectionSlot n k)) =
        [embedZeroSectionSlot n k slot] := rfl
    rw [hmap] at hjet
    exact hjet.symm.trans_ne hslot

/-- A cutoff jet carried only by the inserted real slot lies in the old cutoff
region and outside the projected cutoff region. -/
theorem cutoff_region_splits_on_inserted_slot {Tag : Type} {m : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) {j : Fin m} (c : C.Cutoff) (node : Fin m)
    (earlier : node < j) (dependent : node ∉ Set.range F.freeNode)
    (child_later : ∀ l, l < j → F.coefficient node l = 0)
    (cosineNode : Option (Fin m)) (later : ∀ l, cosineNode = some l → j ≤ l)
    (sign : Bool) {z : ℂ} (hz : z ∈ E.cutoffDomain c)
    (hinserted : (E.cutoff c).jet [(insertedZeroSectionIndex n k, false)] z ≠ 0)
    (hembedded : ∀ slot : ComplexDerivativeSlot (n + k),
      (E.cutoff c).jet [embedZeroSectionSlot n k slot] z = 0) :
    z ∈ SourceMechanism.region E sign
        (SourceMechanism.cutoff c node earlier dependent child_later cosineNode later) ∧
      z ∉ SourceMechanism.region (projectPacketEvaluation U hsec E) sign
        (SourceMechanism.cutoff c node earlier dependent child_later cosineNode later :
          SourceMechanism (pullbackCore C) j) := by
  refine ⟨?_, ?_⟩
  · simp only [SourceMechanism.region]
    exact ⟨hz, (insertedZeroSectionIndex n k, false), hinserted⟩
  · intro hmem
    obtain ⟨_, slot, hslot⟩ :=
      (projected_cutoff_region_iff hsec E c node earlier dependent child_later
        cosineNode later sign z).mp hmem
    exact hslot (hembedded slot)

theorem packetSource_value_outside_region {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (S : PacketSource E sign j H) {z : ℂ}
    (hz : z ∉ SourceMechanism.region E sign S.mechanism) :
    S.value z = 0 := by
  by_contra hne
  exact hz (S.support (by simpa [Function.support] using hne))

/-- A point of the paid source region outside every mechanism region has defect zero in any
decomposition. -/
theorem sourceDecomposition_defect_outside_regions {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j a word direction H) {z : ℂ}
    (hz : z ∈ T.sourceRegion H sign j a)
    (hmiss : ∀ M : SourceMechanism C j, z ∉ SourceMechanism.region E sign M) :
    liftedDefect (a.evaluation E) word direction z = 0 := by
  rw [D.exact_sum z hz]
  exact Finset.sum_eq_zero fun q _ =>
    packetSource_value_outside_region (D.source q) (hmiss _)

theorem atHeight_re (sign : Bool) (u s : ℝ) : (atHeight sign u s).re = u := by
  simp [atHeight]

theorem atHeight_im (sign : Bool) (u s : ℝ) : (atHeight sign u s).im = lateralSign sign * s := by
  simp [atHeight]

theorem lateralSign_sq (sign : Bool) : lateralSign sign * lateralSign sign = 1 := by
  cases sign <;> simp [lateralSign]

theorem signedHeight_atHeight (sign : Bool) (u s : ℝ) :
    signedHeight sign (atHeight sign u s) = s := by
  rw [signedHeight, atHeight_im, ← mul_assoc, lateralSign_sq, one_mul]

/-- Embedded cutoff jets and join collars are the only projected source
regions. An inserted-only cutoff jet meets neither. -/
theorem projected_region_misses_inserted_cutoff {Tag : Type} {m : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) {j : Fin m} {sign : Bool} {z : ℂ}
    (hjets : ∀ (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [embedZeroSectionSlot n k slot] z = 0)
    (hjoin : ∀ i : Fin m, i < j → z ∉ (U.geometry.room sign i).collar)
    (M : SourceMechanism (pullbackCore C) j) :
    z ∉ SourceMechanism.region (projectPacketEvaluation U hsec E) sign M := by
  intro hmem
  cases M with
  | cutoff c node earlier dependent child_later cosineNode later =>
    obtain ⟨_, slot, hslot⟩ :=
      (projected_cutoff_region_iff hsec E c node earlier dependent child_later
        cosineNode later sign z).mp hmem
    exact hslot (hjets c slot)
  | join i earlier =>
    have hgeom : (projectPacketTest U hsec).geometry = U.geometry := rfl
    rw [SourceMechanism.region, hgeom] at hmem
    exact hjoin i earlier hmem

/-- A projected decomposition supported only by inserted cutoff jets and join
collars is zero at a point that meets neither. -/
theorem projected_decomposition_off_embedded_cutoff {Tag : Type} {m : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) {sign : Bool} {j : Fin m}
    {a : PacketAtom (pullbackCore C)}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition (projectPacketEvaluation U hsec E) sign j a word direction H)
    {z : ℂ} (hz : z ∈ (projectPacketTest U hsec).sourceRegion H sign j a)
    (hjets : ∀ (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [embedZeroSectionSlot n k slot] z = 0)
    (hjoin : ∀ i : Fin m, i < j → z ∉ (U.geometry.room sign i).collar) :
    liftedDefect (a.evaluation (projectPacketEvaluation U hsec E)) word direction z = 0 :=
  sourceDecomposition_defect_outside_regions D hz
    (projected_region_misses_inserted_cutoff hsec E hjets hjoin)

/-- A band domain sticks out above its collar. -/
theorem exists_band_domain_outside_collar {sign : Bool} (B : BandRoom sign) {u : ℝ}
    (hu : B.start < u) :
    ∃ z : ℂ, z.re = u ∧ z ∈ B.domain ∧ z ∉ B.collar := by
  have hord := B.ordered u hu
  have hside : 0 < B.sideWidth u := B.side_positive u hu
  have hcolw : 0 < B.collarWidth u := B.collar_positive u hu
  have hstep : B.side u - B.sideWidth u < B.side u + B.sideWidth u := by linarith
  have htop : B.good u + B.collarWidth u < B.upper u :=
    lt_trans (lt_trans hord.2.1 hstep) hord.2.2
  obtain ⟨v, hv_low, hv_high⟩ := exists_between htop
  have hshift : B.good u - B.collarWidth u < B.good u + B.collarWidth u := by linarith
  have hv_above_lower : B.lower u < v := lt_trans (lt_trans hord.1 hshift) hv_low
  refine ⟨atHeight sign u v, atHeight_re sign u v, ?_, ?_⟩
  · have hs : signedHeight sign (atHeight sign u v) = v := signedHeight_atHeight sign u v
    have hre : (atHeight sign u v).re = u := atHeight_re sign u v
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; exact hu
    · rw [hre, hs]; exact hv_above_lower
    · rw [hre, hs]; exact hv_high
  · intro hcol
    have hs : signedHeight sign (atHeight sign u v) = v := signedHeight_atHeight sign u v
    have hre : (atHeight sign u v).re = u := atHeight_re sign u v
    have habs : |signedHeight sign (atHeight sign u v) - B.good (atHeight sign u v).re| <
        B.collarWidth (atHeight sign u v).re := hcol.2
    rw [hre, hs] at habs
    have hpos : 0 < v - B.good u := by linarith
    rw [abs_of_pos hpos] at habs
    have hgt : B.collarWidth u < v - B.good u := by linarith
    exact lt_irrefl _ (lt_trans hgt habs)

/-- Each later band sits strictly above the previous band's collar. -/
theorem band_good_collar_succ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (i : Fin m) (h : i.val + 1 < m)
    {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign i).good u + (G.room sign i).collarWidth u <
      (G.room sign ⟨i.val + 1, h⟩).good u +
        (G.room sign ⟨i.val + 1, h⟩).collarWidth u := by
  have hstart : (G.room sign i).start < u := by
    rw [G.common_start sign i]
    exact hu
  have hstart' : (G.room sign ⟨i.val + 1, h⟩).start < u := by
    rw [G.common_start sign ⟨i.val + 1, h⟩]
    exact hu
  have hord := (G.room sign i).ordered u hstart
  have hside : 0 < (G.room sign i).sideWidth u := (G.room sign i).side_positive u hstart
  have hcol : 0 < (G.room sign ⟨i.val + 1, h⟩).collarWidth u :=
    (G.room sign ⟨i.val + 1, h⟩).collar_positive u hstart'
  have hshift : (G.room sign i).side u - (G.room sign i).sideWidth u <
      (G.room sign i).side u + (G.room sign i).sideWidth u := by linarith
  have hbelow : (G.room sign i).good u + (G.room sign i).collarWidth u <
      (G.room sign i).side u + (G.room sign i).sideWidth u :=
    lt_trans hord.2.1 hshift
  have hnest := G.contours_nested sign i h u hu
  have habove : (G.room sign ⟨i.val + 1, h⟩).good u -
      (G.room sign ⟨i.val + 1, h⟩).collarWidth u <
      (G.room sign ⟨i.val + 1, h⟩).good u +
        (G.room sign ⟨i.val + 1, h⟩).collarWidth u := by linarith
  exact lt_trans (lt_trans hbelow hnest) habove

/-- The collar tops increase from an earlier band to a later one. -/
theorem band_good_collar_add {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (d : ℕ) (i : Fin m)
    (hd : i.val + (d + 1) < m) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign i).good u + (G.room sign i).collarWidth u <
      (G.room sign ⟨i.val + (d + 1), hd⟩).good u +
        (G.room sign ⟨i.val + (d + 1), hd⟩).collarWidth u := by
  induction d generalizing i with
  | zero =>
    exact band_good_collar_succ G sign i hd hu
  | succ d ih =>
    have hd' : i.val + (d + 1) < m := by omega
    have hmid := ih i hd'
    have hk : (i.val + (d + 1)) + 1 < m := by omega
    have hstep := band_good_collar_succ G sign ⟨i.val + (d + 1), hd'⟩ hk hu
    exact lt_trans hmid hstep

/-- A later band has a real-part `u` point below its side and outside every earlier join
collar. -/
theorem exists_later_band_point_outside_earlier_collars {m k : ℕ}
    {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u : ℝ} (hu : G.commonStart < u) :
    ∃ z : ℂ, z.re = u ∧ z ∈ (G.room sign j).belowSide ∧
      ∀ i : Fin m, i < j → z ∉ (G.room sign i).collar := by
  have hstart : (G.room sign j).start < u := by
    rw [G.common_start sign j]
    exact hu
  have hord := (G.room sign j).ordered u hstart
  have hside : 0 < (G.room sign j).sideWidth u := (G.room sign j).side_positive u hstart
  have hcolw : 0 < (G.room sign j).collarWidth u := (G.room sign j).collar_positive u hstart
  obtain ⟨v, hv_low, hv_side⟩ := exists_between hord.2.1
  have hv_high : v < (G.room sign j).upper u := by linarith [hord.2.2]
  have hshift : (G.room sign j).good u - (G.room sign j).collarWidth u <
      (G.room sign j).good u + (G.room sign j).collarWidth u := by linarith
  have hv_above_lower : (G.room sign j).lower u < v :=
    lt_trans (lt_trans hord.1 hshift) hv_low
  refine ⟨atHeight sign u v, atHeight_re sign u v, ?_, ?_⟩
  · have hs : signedHeight sign (atHeight sign u v) = v := signedHeight_atHeight sign u v
    have hre : (atHeight sign u v).re = u := atHeight_re sign u v
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hre]
      exact hstart
    · rw [hre, hs]
      exact hv_above_lower
    · rw [hre, hs]
      exact hv_high
    · rw [hre, hs]
      linarith
  · intro i hi hcol
    have hvals : i.val < j.val := hi
    have hs : signedHeight sign (atHeight sign u v) = v := signedHeight_atHeight sign u v
    have hre : (atHeight sign u v).re = u := atHeight_re sign u v
    have hstart_i : (G.room sign i).start < u := by
      rw [G.common_start sign i]
      exact hu
    have hcoli : 0 < (G.room sign i).collarWidth u :=
      (G.room sign i).collar_positive u hstart_i
    have hd : i.val + ((j.val - i.val - 1) + 1) < m := by
      have hjm : j.val < m := j.isLt
      omega
    have hchain := band_good_collar_add G sign (j.val - i.val - 1) i hd hu
    have hidx : (⟨i.val + ((j.val - i.val - 1) + 1), hd⟩ : Fin m) = j := by
      apply Fin.ext
      have hjm : j.val < m := j.isLt
      simp
      omega
    rw [hidx] at hchain
    have habs : |signedHeight sign (atHeight sign u v) -
        (G.room sign i).good (atHeight sign u v).re| <
        (G.room sign i).collarWidth (atHeight sign u v).re := hcol.2
    rw [hre, hs] at habs
    have hbelow : (G.room sign i).good u + (G.room sign i).collarWidth u < v :=
      lt_trans hchain hv_low
    have hpos : 0 < v - (G.room sign i).good u := by linarith [hbelow, hcoli]
    rw [abs_of_pos hpos] at habs
    have hgt : (G.room sign i).collarWidth u < v - (G.room sign i).good u := by linarith
    exact lt_irrefl _ (lt_trans hgt habs)

/-- Where every embedded cutoff jet vanishes, the later-band point above the
earlier collars has projected defect zero. -/
theorem projected_decomposition_above_earlier_collars {Tag : Type} {m : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) {sign : Bool} {j : Fin m}
    {a : PacketAtom (pullbackCore C)}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition (projectPacketEvaluation U hsec E) sign j a word direction H)
    {u : ℝ} (hu : U.geometry.commonStart < u) (hready : H.Ready U.path u)
    (hwin : U.workingAnchor - W.backstep ≤ u)
    (hdemand : ∀ z ∈ (U.geometry.room sign j).belowSide,
      (projectPacketTest U hsec).SourceDemandAt a z)
    (hjets : ∀ (z : ℂ) (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [embedZeroSectionSlot n k slot] z = 0) :
    ∃ z : ℂ, z.re = u ∧ z ∈ (U.geometry.room sign j).domain ∧
      liftedDefect (a.evaluation (projectPacketEvaluation U hsec E)) word direction z = 0 := by
  obtain ⟨z, hre, hband, hjoin⟩ :=
    exists_later_band_point_outside_earlier_collars U.geometry hu
  refine ⟨z, hre, hband.1, ?_⟩
  have hready' : H.Ready U.path z.re := by
    rw [hre]
    exact hready
  have hwin' : U.workingAnchor - W.backstep ≤ z.re := by
    rw [hre]
    exact hwin
  exact projected_decomposition_off_embedded_cutoff hsec E D
    ⟨⟨hband, hwin', hready'⟩, hdemand z hband⟩ (fun c slot => hjets z c slot) hjoin

/-- Vanishing one-slot cutoff jets and a point outside every earlier collar
miss every source region. -/
theorem region_misses_vanishing_cutoff {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {j : Fin m} {sign : Bool} {z : ℂ}
    (hjets : ∀ (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [slot] z = 0)
    (hjoin : ∀ i : Fin m, i < j → z ∉ (T.geometry.room sign i).collar)
    (M : SourceMechanism C j) :
    z ∉ SourceMechanism.region E sign M := by
  intro hmem
  cases M with
  | cutoff c _ _ _ _ _ _ =>
    simp only [SourceMechanism.region] at hmem
    rcases hmem with ⟨_, ⟨slot, hjet⟩⟩
    exact hjet (hjets c slot)
  | join i earlier =>
    simp only [SourceMechanism.region] at hmem
    exact hjoin i earlier hmem

/-- Where every one-slot cutoff jet vanishes, a later band above the earlier
collars has defect zero in any decomposition. -/
theorem decomposition_above_earlier_collars {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m}
    (D : SourceDecomposition E sign j a word direction H) {u : ℝ}
    (hu : T.geometry.commonStart < u) (hready : H.Ready T.path u)
    (hwin : T.workingAnchor - R.backstep ≤ u)
    (hdemand : ∀ z ∈ (T.geometry.room sign j).belowSide, T.SourceDemandAt a z)
    (hjets : ∀ (z : ℂ) (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [slot] z = 0) :
    ∃ z : ℂ, z.re = u ∧ z ∈ (T.geometry.room sign j).domain ∧
      liftedDefect (a.evaluation E) word direction z = 0 := by
  obtain ⟨z, hre, hband, hjoin⟩ :=
    exists_later_band_point_outside_earlier_collars T.geometry hu
  refine ⟨z, hre, hband.1, ?_⟩
  have hready' : H.Ready T.path z.re := by
    rw [hre]
    exact hready
  have hwin' : T.workingAnchor - R.backstep ≤ z.re := by
    rw [hre]
    exact hwin
  apply sourceDecomposition_defect_outside_regions D ⟨⟨hband, hwin', hready'⟩, hdemand z hband⟩
  intro M
  exact region_misses_vanishing_cutoff E (fun c slot => hjets z c slot) hjoin M

/-- A nonzero defect at every later-band point of real part `u` admits no
source decomposition once the one-slot cutoff jets vanish. -/
theorem no_decomposition_of_nonzero_defect {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) {sign : Bool} {j : Fin m} {a : PacketAtom C}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H : RateThreshold m} {u : ℝ}
    (hjets : ∀ (z : ℂ) (c : C.Cutoff) (slot : ComplexDerivativeSlot (n + k)),
      (E.cutoff c).jet [slot] z = 0)
    (hdefect : ∀ z : ℂ, z.re = u → z ∈ (T.geometry.room sign j).domain →
      liftedDefect (a.evaluation E) word direction z ≠ 0)
    (hu : T.geometry.commonStart < u) (hready : H.Ready T.path u)
    (hwin : T.workingAnchor - R.backstep ≤ u)
    (hdemand : ∀ z ∈ (T.geometry.room sign j).belowSide, T.SourceDemandAt a z) :
    IsEmpty (SourceDecomposition E sign j a word direction H) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨z, hre, hdom, hzero⟩ :=
    decomposition_above_earlier_collars E D hu hready hwin hdemand hjets
  exact hdefect z hre hdom hzero

#print axioms realOrdinaryProjection
#print axioms realOrdinaryProjection_apply
#print axioms realOrdinaryProjection_zero
#print axioms projectResponseTest
#print axioms projectResponse_sameInputs
#print axioms pullbackAtom
#print axioms pullbackAtom_function
#print axioms pullbackAtom_jet
#print axioms embedDefectDirection
#print axioms pullback_liftedDefect
#print axioms projectControlledTests
#print axioms pushControlledTests_covers
#print axioms pushed_family_response
#print axioms sameInputs_section_value
#print axioms projectPacketTest_input
#print axioms projectPacketEvaluation
#print axioms embedZeroSectionIndex_ne_inserted
#print axioms insertedCutoffValue_bounds
#print axioms insertedRealPart_slot_jet
#print axioms insertedRealPart_inserted_jet
#print axioms insertedRealPart_embedded_jet
#print axioms insertedCutoffValue_fderiv
#print axioms insertedCutoffValue_slot_jet
#print axioms insertedCutoffValue_inserted_jet
#print axioms insertedCutoffValue_embedded_jet
#print axioms embeddedImagPart_slot_jet
#print axioms embeddedImagPart_defect
#print axioms projectPacketEvaluation_cutoff_jet
#print axioms projected_cutoff_region_iff
#print axioms cutoff_region_splits_on_inserted_slot
#print axioms packetSource_value_outside_region
#print axioms sourceDecomposition_defect_outside_regions
#print axioms projected_region_misses_inserted_cutoff
#print axioms projected_decomposition_off_embedded_cutoff
#print axioms exists_band_domain_outside_collar
#print axioms band_good_collar_succ
#print axioms band_good_collar_add
#print axioms exists_later_band_point_outside_earlier_collars
#print axioms projected_decomposition_above_earlier_collars
#print axioms region_misses_vanishing_cutoff
#print axioms decomposition_above_earlier_collars
#print axioms no_decomposition_of_nonzero_defect

end Hilbert16.OrdinaryProducers
