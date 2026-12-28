import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
/-! # Initial chart evaluations on rebuilt angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {R Q : PacketRequest m n k b} {T : PacketTest F n b R} {U : PacketTest F n b Q}

local notation "Core" => initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl

private theorem ordinaryPart_input (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input]

private theorem sameFreeInput (free : U.path.freeLog = T.path.freeLog) (z : ℂ)
    (l : Fin k) : U.input z (Fin.natAdd n l) = T.input z (Fin.natAdd n l) := by
  simp [PacketTest.input, free]

private theorem freeLogDomain_input (free : U.path.freeLog = T.path.freeLog)
    (tag : FlagLift F) (z : ℂ) :
    U.input z ∈ flagFreeLogDomain tag ↔ T.input z ∈ flagFreeLogDomain tag := by
  have coord := sameFreeInput free z
  cases tag with
  | none =>
    change (∀ l, U.input z (Fin.natAdd n l) ∈ Complex.slitPlane) ↔
      (∀ l, T.input z (Fin.natAdd n l) ∈ Complex.slitPlane)
    simp only [coord]
  | some old =>
    simp only [flagFreeLogDomain, mem_ofPred_eq, pathSlowCoordinate, coord]

private theorem freeLog_input (free : U.path.freeLog = T.path.freeLog)
    (tag : FlagLift F) (z : ℂ) :
    flagFreeLog tag (U.input z) = flagFreeLog tag (T.input z) := by
  funext l
  cases tag <;> simp only [flagFreeLog, pathSlowCoordinate, sameFreeInput free z]

/-- A tag covers a band when it recovers the selected free logarithms on
the whole room. The condition concerns only the independent free inputs.
Source: 03-separation.tex:106–109; 04-calculus.tex:141–173. -/
def InitialChartBandTagValid (U : PacketTest F n b Q) (sign : Bool) (j : Fin m)
    (tag : FlagLift F) : Prop :=
  ∀ z ∈ (U.geometry.room sign j).domain,
    U.input z ∈ flagFreeLogDomain tag ∧ flagFreeLog tag (U.input z) = U.path.freeLog z

/-- In a rebuilt band, the old tag still recovers the free logarithms
wherever the original band covered the same parameter.
Source: 03-separation.tex:106–109; 04-calculus.tex:141–173,663–674. -/
theorem initialChart_retainedBandTag
    (seed : PacketFlagEvaluation Core T) (free : U.path.freeLog = T.path.freeLog)
    (sign : Bool) (j : Fin m)
    (inside : (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain) :
    InitialChartBandTagValid U sign j (seed.lift sign j) := by
  intro z newRoom
  have oldRoom := inside newRoom
  have oldLog (l : Fin m) :
      T.input z ∈ flagLogDomain E (seed.lift sign j) ∧
        flagLogarithms E (seed.lift sign j) (T.input z) l =
          (T.geometry.determination sign j).logarithm l z := by
    obtain ⟨W, rep, _, hzW, htag, hlocal⟩ :=
      (seed.logarithm sign j l).locally_represented z oldRoom
    have hrep : rep = seed.lift sign j := htag.trans (seed.logarithm_lift sign j l)
    obtain ⟨hdom, hvalue⟩ := hlocal z ⟨hzW, oldRoom⟩
    change T.input z ∈ flagLogDomain E rep at hdom
    have hzero := hvalue []
    change (seed.logarithm sign j l).jet [] z = flagLogarithms E rep (T.input z) l at hzero
    subst rep
    exact ⟨hdom, hzero.symm.trans (seed.logarithm_identity sign j l z oldRoom)⟩
  refine ⟨(freeLogDomain_input free _ z).2 (oldLog ⟨0, hm⟩).1.1, ?_⟩
  rw [freeLog_input free _ z, free]
  funext l
  have hl := (oldLog (F.freeNode l)).2
  unfold flagLogarithms at hl
  rw [flagLogVector_free] at hl
  exact hl.trans ((T.geometry.determination sign j).free_identity z
    (T.geometry.domain_inside sign j oldRoom) l)

private theorem bandLogarithms_at_tag (rooms : ChartTestRooms E U)
    (chart : Q.ordinary.larger ⊆ E.domain) (sign : Bool) (j : Fin m) (tag : FlagLift F)
    (valid : InitialChartBandTagValid U sign j tag) {z : ℂ}
    (hz : z ∈ (U.geometry.room sign j).domain) :
    U.input z ∈ flagLogDomain E tag ∧
      ∀ l, flagLogarithms E tag (U.input z) l =
        (U.geometry.determination sign j).logarithm l z := by
  have hdom : U.input z ∈ flagLogDomain E tag := by
    refine ⟨(valid z hz).1, ?_⟩
    change complexOrdinaryPart (U.input z) ∈ E.domain
    rw [ordinaryPart_input]
    exact chart (U.room_ordinary_range hz).2
  have hdet := U.geometry.domain_inside sign j hz
  have unique :
      (fun l => (U.geometry.determination sign j).logarithm l z) =
        flagLogarithms E tag (U.input z) := by
    unfold flagLogarithms
    apply flagLogVector_unique
    · intro l
      rw [(U.geometry.determination sign j).free_identity z hdet l, (valid z hz).2]
    · intro l hl
      rw [(U.geometry.determination sign j).dependency_identity z hdet l hl,
        rooms.1 sign j z hz l, ordinaryPart_input]
  exact ⟨hdom, fun l => (congrFun unique l).symm⟩

/-- Evaluate the rebuilt flag at tags that cover its free inputs.
Source: 03-separation.tex:106–109; 04-calculus.tex:108–122,141–173. -/
def initialChart_flagEvaluationAt (tags : Bool → Fin m → FlagLift F)
    (root : tags true ⟨0, hm⟩ = tags false ⟨0, hm⟩)
    (rooms : ChartTestRooms E U) (chart : Q.ordinary.larger ⊆ E.domain)
    (valid : ∀ sign j, InitialChartBandTagValid U sign j (tags sign j)) :
    PacketFlagEvaluation Core U := by
  have logarithms (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (U.geometry.room sign j).domain) :=
    bandLogarithms_at_tag rooms chart sign j (tags sign j) (valid sign j) hz
  refine
    { lift := tags
      root_lifts := root
      background := fun sign j l =>
        { lift := tags sign j
          jet := fun word z => complexIndependentJet word
            ((flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value (tags sign j)) (U.input z)
          locally_represented := fun z _ =>
            ⟨univ, tags sign j, isOpen_univ, mem_univ _, rfl,
              fun w hw => ⟨by
                change complexOrdinaryPart (U.input w) ∈ E.domain
                rw [ordinaryPart_input]
                exact chart (U.room_ordinary_range hw.2).2,
                fun _ => rfl⟩⟩ }
      logarithm := fun sign j l =>
        { lift := tags sign j
          jet := fun word z => complexIndependentJet word
            ((flagLogarithm E l).value (tags sign j)) (U.input z)
          locally_represented := fun z _ =>
            ⟨univ, tags sign j, isOpen_univ, mem_univ _, rfl,
              fun w hw => ⟨(logarithms sign j hw.2).1, fun _ => rfl⟩⟩ }
      background_lift := fun _ _ _ => rfl
      logarithm_lift := fun _ _ _ => rfl
      background_identity := ?_
      logarithm_identity := fun sign j l z hz => (logarithms sign j hz).2 l
      cutoffDomain := fun c => Empty.elim c
      cutoff := fun c => Empty.elim c }
  intro sign j l z hz
  change (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value (tags sign j) (U.input z) = _
  rw [FlagRawJet.flagBackgroundRaw_zero, ordinaryPart_input]
  exact (rooms.1 sign j z hz l).symm

/-- Rebuild the full flag seed at the old tags when the new angular rooms
stay inside the old ones.
Source: 03-separation.tex:106–109; 04-calculus.tex:108–122,141–173. -/
def initialChart_retainedFlagEvaluation
    (seed : PacketFlagEvaluation Core T) (free : U.path.freeLog = T.path.freeLog)
    (rooms : ChartTestRooms E U) (chart : Q.ordinary.larger ⊆ E.domain)
    (inside : ∀ sign j, (U.geometry.room sign j).domain ⊆ (T.geometry.room sign j).domain) :
    PacketFlagEvaluation Core U :=
  initialChart_flagEvaluationAt seed.lift seed.root_lifts rooms chart
    (fun sign j => initialChart_retainedBandTag seed free sign j (inside sign j))

#print axioms initialChart_retainedBandTag
#print axioms initialChart_flagEvaluationAt
#print axioms initialChart_retainedFlagEvaluation

end Hilbert16.LocalElimination
