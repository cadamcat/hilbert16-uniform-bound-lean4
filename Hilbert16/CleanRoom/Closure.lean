import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Packet calculus on a finite history

Every call is made on the slots reached by the chosen chronological
construction. Formula arguments are tested before insertion of the
next unknown variable. Real identities are required only on the
room of the resulting operation.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A positive calculated expression has an ordinary germ and may
be added to the old slots on their common product room.
Source: `04-calculus.tex:197–241,561–586`, `05-elimination.tex:48–67,283–288`. -/
def Formed (f : PacketFormula (d + 1) N M K) : Prop :=
  ∃ ok : (H.packet f).isSome,
    let R := (H.packet f).get ok
    Result (fun i => (Y i).core) B (H.value f) R ∧
    (R.Positive → Stage.canStore Y B f ok ∧ Nonempty (OrdinaryPacketLimit R))

/-- The selected sequence still enters the room of the result when
a regular analytic operation shortens the free domain. -/
theorem Formed.tail {H : StageHistory source Y B} {f : PacketFormula (d + 1) N M K}
    (h : H.Formed f) : ∃ ok : (H.packet f).isSome,
      ∀ᶠ a in atTop, B.point a ∈ ((H.packet f).get ok).core.realDomain := by
  obtain ⟨ok, result, _⟩ := h
  exact ⟨ok, PacketFormula.result_tail Y B result⟩

/-- Move a whole finite list together. For a section only a retained
subsequence may lie in the domain of the projected chart.
Source: `04-calculus.tex:95–127,1107–1137`, `05-elimination.tex:710–748`. -/
def OrdinaryChanges (_H : StageHistory source Y B) : Prop :=
  ∀ {l : ℕ} {c' : Space l} (t : Move c c'), ∃ ok : (t.calculate Y).isSome,
    ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (t.slots Y ok 0).core (t.sample K (B.point ∘ s))

/-- Restrict the current chart to a smaller product retaining the
specified anchors. Source: `04-calculus.tex:223–241`, `05-elimination.tex:691–705`. -/
def Restrictions (_H : StageHistory source Y B) : Prop :=
  ∀ (U : Set (Space N)) (W : Set (Space K)), Inside (Y 0).core U W →
    (∀ a, B.point a ∈ productSet U W) → Stage.cuttable Y U W

/-- The limit and regularity test concern exactly the slots read by
the system. The branch and all the stored scalars use one graph.
Source: `04-calculus.tex:210–241,675–687,943–1105`. -/
def RegularSystems {q : ℕ} {r : Space q}
    {X : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c r)}
    {W : PacketRegimeWitness (X 0).core} (H : StageHistory source X W) : Prop :=
  ∀ (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular X indices),
    H.RawSolve indices reg ∧ ∃ ok : (Stage.solveWithRaws X W indices H.ready reg).isSome,
      ∃ s : ℕ → ℕ, StrictMono s ∧
        RegimeAt (((Stage.solveWithRaws X W indices H.ready reg).get ok).scalar 0).core
          (fun a => eraseGraphState (W.point (s a)))

/-- Extend the list by the actual positive result. The ordinary and
free inputs are the ones on the retained tail of this calculation. -/
def absorb (f : PacketFormula (d + 1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok) :
    StageHistory source (Stage.store Y B f ok stored) (Stage.storeAnchors Y B f ok H.ready stored) :=
  ⟨H.oldFree, .absorb H.chain H.ready f adm ok pos stored⟩

end StageHistory

namespace Packages

/-- Formula-to-packet closure for each reached chart. Independent
derivatives and raw arithmetic allow negative orders. An analytic
input must satisfy the actual bound and limiting-domain tests of
`Admissible`. Positive results can be stored before the next change.
The square case uses the graph construction on the actual old slots.
Its other raw outputs remain available for arbitrary further operations
on the same prepared scalar, with the angular estimates for positives.
The calculus also supplies, at every reached chart in its own
coordinates, bounded jets of the backgrounds of its dependent nodes,
one order at a time, on an ordinary room about the anchors with a free
room that may depend on the anchor, with no loss in the width.
Source: `04-calculus.tex:141–158,185–241,245–402,561–652,943–1105`,
`05-elimination.tex:48–67,120–129,156–163,264–293,319–328`. -/
def FormulaPacketClosure (source : RootCertificate P A) : Prop :=
  (∀ (X : Endpoint source),
    (∀ f, Stage.wellFormed X.slots X.anchors f → X.history.Formed f) ∧
      X.history.OrdinaryChanges ∧ X.history.Restrictions) ∧
  (∀ {Tag : Type} {M K l d q : ℕ} {G : FlagSignature M K} {c : Space l} {r : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c r)}
      {W : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y W), H.RegularSystems) ∧
  StackCalculus source.prepared ∧
  ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point

end Packages

namespace Endpoint

/-- Applying the calculus to the actual normalizing division gives
a positive, storable result. Its zero coefficient is the selected
leading coefficient of the scalar, on both sides.
Source: `05-elimination.tex:687–705`. -/
theorem leading_normalization (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero) :
    ∃ ok : (X.history.packet (X.division i h)).isSome,
      let R := (X.history.packet (X.division i h)).get ok
      R.Positive ∧ Stage.canStore X.slots X.anchors (X.division i h) ok ∧
      Nonempty (OrdinaryPacketLimit R) ∧
      (∀ sign, (R.core.tree.array sign).coeff 0 =
        ((X.slots i).core.tree.array sign).coeff (X.firstExponent i h)) ∧
      ∀ x ∈ R.core.realDomain, (X.slots i).value x =
        X.field.monomial (X.firstExponent i h) x * R.value x := by
  obtain ⟨ok, _, pay⟩ := (calculus.1 X).1 _ (X.division_wellFormed i h)
  obtain ⟨pos, coeff, actual⟩ := X.normalized i h (Option.some_get ok).symm
  exact ⟨ok, pos, (pay pos).1, (pay pos).2, coeff, actual⟩

end Endpoint

#print axioms StageHistory.Formed.tail
#print axioms Packages.FormulaPacketClosure
#print axioms Endpoint.leading_normalization

end Hilbert16.CleanRoom
