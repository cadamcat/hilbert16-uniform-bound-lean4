import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootFloor
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TestedPrimitive
import Hilbert16.CleanRoom.Tools.ActiveFlagRebase
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! A primitive library retested relative to the actual starting
expression of a previously reached chart. Source: `04-calculus.tex:1107–1144`,
`05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

private theorem first_after_append {D E : Endpoint source} {i : Instruction}
    {f : Space (E.n + E.k) → Space (D.n + D.k)} {s : ℕ → ℕ}
    (path : E.path = Position.append D D.path i f s) : E.first = D.first := by
  unfold first
  rw [path]
  cases D.path <;> rfl

end Endpoint

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

/-- The first endpoint of a history is a primitive start. -/
theorem StageChain.first_empty {free : Fin k ↪o Fin K} (H : StageChain source free Y B) :
    H.endpoint.first.path = [] := by
  induction H with
  | start O _ => rfl
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    have e : (H.absorb r f adm ok pos can).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := .absorb f) (f := id)
        (s := fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih
  | move H M ok points ih =>
    have e : (H.move M ok points).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := M.instruction) (f := M.input K) (s := id) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih
  | @implicit _ _ _ _ c u Y B H idx r reg ok s strict along ih =>
    have e : (H.implicit idx r reg ok s strict along).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := .solve c u idx)
        (f := ((Stage.solveWithRaws Y B idx r reg).get ok).input) (s := s) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih
  | adjust H offset small fixed ok ih =>
    have e : (H.adjust offset small fixed ok).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := .adjust) (f := id) (s := id) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih
  | narrow H U W cut points ih =>
    have e : (H.narrow U W cut points).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := .narrow U W) (f := id) (s := id) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih
  | subsequence H s strict ih =>
    have e : (H.subsequence s strict).endpoint.first = H.endpoint.first :=
      Endpoint.first_after_append (i := .select) (f := id) (s := s) rfl
    exact (congrArg (fun E : Endpoint source => E.path = []) e).mpr ih

theorem Endpoint.first_empty (X : Endpoint source) : X.first.path = [] := X.history.chain.first_empty

/-- The selected enlarged primitive, with the exact occurrence
comparison relative to the given earlier primitive. Every added
row is tested on its own analytic ordinary germ. The unit slice
fixes the original free inputs, allowing later corrections of
previously inserted residuals. -/
def RelativePrimitiveTest (D : Endpoint source)
    (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (free : Fin D.k ↪o Fin W.freeCount) : Prop :=
  ∃ (U : Type) (Z : Fin (D.d+1) → RealPacketField U W.signature W.ordinaryCount W.flag.ordinaryLimit)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    let J := H.endpoint
    ∃ (g : Retention D J) (s t : ℕ → ℕ), g.Primitive s ∧ g.CommonReal ∧
      g.node = W.oldNode ∧ g.free = free ∧ g.ordinary = W.retainedOrdinary ∧ StrictMono t ∧
      (∀ a, J.index a = D.index (W.subsequence (t a))) ∧
      (∀ a, B.point a = Refinement.point W (t a)) ∧
      Refinement.Added W (Z 0).core ∧
      (∀ᶠ a in atTop, ∀ x : Space W.freeCount, dist x (J.field.freeInput (B.point a)) < 1 →
        (∀ j, x (J.oldFree j) = J.field.freeInput (B.point a) (J.oldFree j)) → x ∈ (Z 0).core.freeDomain)

/-- Relative retesting of each eligible extension of the actual
primitive. No previous ordinary substitution is repeated as part
of the primitive test. -/
def RelativePrimitiveLibrary (source : RootCertificate P A) : Prop :=
  ∀ (D : Endpoint source) (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (free : Fin D.k ↪o Fin W.freeCount), D.path = [] → FloorPlan.eligible W free →
      RelativePrimitiveTest D W free

namespace FloorPlan

/-- At the original root, the library supplies the actual relative
receipt, including the comparison on the common admitted inputs. -/
theorem relative_root_test (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (R : FloorPlan (atRoot source pos record))
    (rows : Rows R.extension (fun _ _ => True)) :
    RelativePrimitiveTest (atRoot source pos record) R.extension R.free := by
  have ok := Refinement.retest_of_eligible source R.extension R.free recorded pos
    ⟨R.preserves,R.ordinary,R.retained,R.centered,rows⟩
  let H := StageHistory.start (R.origin ok rows)
  let g := R.rootRetention ok rows
  let t (a : ℕ) := a + R.firstIndex ok
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have test := Refinement.tested source R.extension R.free ok
  refine ⟨_,_,_,H,g,Refinement.clock source R.extension R.free ok,t,R.tested_primitive ok rows,?_,
    rfl,rfl,rfl,ht,fun _ => rfl,R.first_point ok rows,test.2.2.2.1.2,?_⟩
  · intro x hx _
    obtain ⟨_,_,value,scale⟩ := test.2.2.1 x hx
    refine ⟨rfl,fun i => ?_,fun _ => ?_⟩
    · exact (congrFun (RealPacketField.scale_eq_real (Refinement.field source R.extension R.free ok) x hx)
        (R.extension.oldNode i)).trans (scale i).1
    · exact (congrArg Complex.re value).trans (Complex.ofReal_re _)
  · filter_upwards [ht.tendsto_atTop.eventually (Refinement.tested_slice source R.extension R.free ok)] with a room x near fixed
    have e : H.endpoint.field.freeInput (H.endpoint.anchors.point a) =
        fun j => R.extension.flag.sequence.scale (t a) (R.extension.signature.freeNode j) := by
      funext j
      change H.endpoint.anchors.point a (Fin.natAdd H.endpoint.n j) = _
      erw [R.first_point ok rows]
      exact Fin.append_right _ _ _
    apply room x
    · exact e ▸ near
    · intro j
      exact (fixed j).trans (congrFun e (R.free j))

/-- The selected root certificate supplies every eligible relative
extension of the original starting packet. -/
theorem relative_eligible_atRoot (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (W : FlagSaturation (packetOrdinaryFlag (atRoot source pos record).field.core (atRoot source pos record).anchors))
    (free : Fin k ↪o Fin W.freeCount) (allowed : eligible W free) :
    RelativePrimitiveTest (atRoot source pos record) W free := by
  let j := W.oldNode P.core.firstBand
  let exponent : Space W.scaleCount := Pi.single j 1
  have strict : 0 < exponentOfCoordinates W.scaleCount exponent := by
    rw [← exponentOfCoordinates_zero W.scaleCount]
    apply exponentOfCoordinates_lt_of_first_difference 0 exponent j
    · intro i hi
      simp only [exponent,Pi.zero_apply,Pi.single_eq_of_ne hi.ne]
    · simp [exponent]
  let R : FloorPlan (atRoot source pos record) := ⟨W,free,allowed.1,allowed.2.1,allowed.2.2.1,
    allowed.2.2.2.1,exponent,strict,none⟩
  exact relative_root_test pos record recorded R allowed.2.2.2.2

end FloorPlan

#print axioms FloorPlan.relative_root_test
#print axioms FloorPlan.relative_eligible_atRoot

end Hilbert16.CleanRoom
