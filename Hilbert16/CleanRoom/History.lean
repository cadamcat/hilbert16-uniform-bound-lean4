import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-!
# Chronological history of a chart on independent variables

Slot zero is the pullback of the scalar of the starting chart. Each
additional slot is obtained by evaluating a finite expression before
the next change. Regular equations name slots while all the unknown
coordinates are still independent.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

def reindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : PacketCore Tag F n b} (A : PacketRegimeWitness K) (s : ℕ → ℕ) (hs : StrictMono s) :
    PacketRegimeWitness K where
  point := A.point ∘ s
  admissible a := A.admissible (s a)
  ordinary_converges := A.ordinary_converges.comp hs.tendsto_atTop
  flag := A.flag.reindex s hs
  flag_saturated := A.flag_saturated.reindex s hs
  flag_scale a i := A.flag_scale (s a) i
  flag_background a i := A.flag_background (s a) i

/-- Finite histories over the starting chart. A move acts simultaneously
on all old scalars. Point corrections change only the reference sequence,
and an implicit step uses a single branch of the calculated system.
Source: `05-elimination.tex:35–58,254–269,283–288,319–332,387–400,710–748`,
`04-calculus.tex:185–241,1089–1137`. -/
inductive StageChain {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) {m k : ℕ} {F : FlagSignature m k} (free : Fin k₀ ↪o Fin k) :
    {Tag : Type} → {n d : ℕ} → {b : Space n} →
    (Y : Fin (d + 1) → RealPacketField Tag F n b) → PacketRegimeWitness (Y 0).core → Type 1
  | start {Tag : Type} {n : ℕ} {b : Space n} {X : RealPacketField Tag F n b}
      {B : PacketRegimeWitness X.core} (origin : Origin source X B) (initial : free = origin.oldFree) :
      StageChain source free (d := 0) (fun _ => X) B
  | absorb {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B) (ready : Stage.Ready Y)
      (f : PacketFormula (d + 1) n m k) (admissible : Stage.wellFormed Y B f)
      (ok : (f.interpret Y B).isSome) (pos : ((f.interpret Y B).get ok).Positive)
      (can : Stage.canStore Y B f ok) :
      StageChain source free (Stage.store Y B f ok can)
        (Stage.storeAnchors Y B f ok ready can)
  | move {Tag : Type} {n l d : ℕ} {b : Space n} {c : Space l}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B) (M : Move b c) (ok : (M.calculate Y).isSome)
      (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point)) :
      StageChain source free (M.slots Y ok) points.choose
  | implicit {Tag : Type} {n d q : ℕ} {b : Space n} {u : Space q}
      {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
      {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B) (indices : Fin q → Fin (d + 1))
      (ready : Stage.Ready Y) (reg : Stage.Regular Y indices)
      (ok : (Stage.solveWithRaws Y B indices ready reg).isSome)
      (s : ℕ → ℕ) (strict : StrictMono s)
      (along : RegimeAt (((Stage.solveWithRaws Y B indices ready reg).get ok).scalar 0).core
        (fun a => eraseGraphState (B.point (s a)))) :
      StageChain source free ((Stage.solveWithRaws Y B indices ready reg).get ok).scalar along.choose
  /-- The correction may move an exogenous promotion residual, even
  when its last member is free, while the original free inputs remain
  fixed. Source: `05-elimination.tex:138–155,334–378,387–400`,
  `04-calculus.tex:1109–1135`. -/
  | adjust {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B)
      (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
      (fixed : ∀ a i, offset a (Fin.natAdd n (free i)) = 0)
      (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
      StageChain source free Y ok.choose
  | narrow {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B) (U : Set (Space n)) (W : Set (Space k))
      (h : Stage.cuttable Y U W) (points : ∀ a, B.point a ∈ productSet U W) :
      StageChain source free (Stage.cut Y U W h) (Stage.cutAnchors Y B U W h points)
  | subsequence {Tag : Type} {n d : ℕ} {b : Space n}
      {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
      (history : StageChain source free Y B) (s : ℕ → ℕ) (strict : StrictMono s) :
      StageChain source free Y (reindex B s strict)

/-- The order embedding of the original free inputs is fixed by
the very first chart and is unchanged throughout the chain.
Source: `04-calculus.tex:1109–1135`, `05-elimination.tex:138–155,623–626`. -/
structure StageHistory {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
    {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
    (source : RootCertificate P A) {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) : Type 1 where
  oldFree : Fin k₀ ↪o Fin k
  chain : StageChain source oldFree Y B

namespace StageChain

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

variable {free : Fin k₀ ↪o Fin k}

theorem ready (H : StageChain source free Y B) : Stage.Ready Y := by
  induction H with
  | start O _ =>
    refine ⟨O.record, fun _ => O.positive, ?_, fun _ => rfl⟩
    exact fun _ => ⟨rfl, rfl, rfl, rfl, Subset.rfl,
      fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩
  | @absorb _ _ _ _ Y B _ _ f _ ok pos can ih =>
    exact Stage.ready_store Y B f ok ih pos can
  | move _ M ok _ _ => exact M.ready _ ok
  | @implicit _ _ _ _ _ _ Y B _ idx h reg ok _ _ _ _ =>
    exact Stage.selected_ready Y B idx h reg ok
  | adjust _ _ _ _ _ ih => exact ih
  | narrow _ U W h _ ih => exact Stage.ready_cut _ ih U W h
  | subsequence _ _ _ ih => exact ih

/-- A retest without any intermediate change of free inputs. -/
def fixedFree : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _, _, _, _, _, _, .start _ _ => True
  | _, _, _, _, _, _, .absorb H _ _ _ _ _ _ => H.fixedFree
  | _, _, _, _, _, _, .move H _ _ _ => H.fixedFree
  | _, _, _, _, _, _, .implicit H _ _ _ _ _ _ _ => H.fixedFree
  | _, n, _, _, _, _, .adjust H offset _ _ _ =>
      H.fixedFree ∧ ∀ a (j : Fin k), offset a (Fin.natAdd n j) = 0
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.fixedFree
  | _, _, _, _, _, _, .subsequence H _ _ => H.fixedFree

end StageChain

namespace StageHistory

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

def start {X : RealPacketField Tag F n b} {W : PacketRegimeWitness X.core}
    (O : Origin source X W) : StageHistory source (d := 0) (fun _ => X) W :=
  ⟨O.oldFree, .start O rfl⟩

def adjust (H : StageHistory source Y B) (offset : ℕ → Space (n + k))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    StageHistory source Y ok.choose :=
  ⟨H.oldFree, .adjust H.chain offset small fixed ok⟩

theorem ready (H : StageHistory source Y B) : Stage.Ready Y := H.chain.ready

theorem laws (H : StageHistory source Y B) (i : Fin (d + 1)) : ComplexDatumLaw (Y i).core :=
  H.ready.law i

theorem positive (H : StageHistory source Y B) (i : Fin (d + 1)) : (Y i).Positive :=
  H.ready.2.1 i

theorem compatible (H : StageHistory source Y B) : Compatible (Y 0).core (fun i => (Y i).core) :=
  H.ready.2.2.1

theorem slot_domain (H : StageHistory source Y B) (i : Fin (d + 1)) :
    (Y i).core.realDomain = (Y 0).core.realDomain := H.ready.2.2.2 i

def packet (_ : StageHistory source Y B) (f : PacketFormula (d + 1) n m k) :=
  f.interpret Y B

def value (_ : StageHistory source Y B) (f : PacketFormula (d + 1) n m k) :=
  f.value Y

theorem packet_result (H : StageHistory source Y B) (f : PacketFormula (d + 1) n m k)
    {R : RealPacketField Tag F n b} (ok : H.packet f = some R) :
    Result (fun i => (Y i).core) B (H.value f) R :=
  PacketFormula.result Y B H.ready.1 H.compatible H.slot_domain (fun i _ => H.positive i) f ok

#print axioms ready
#print axioms packet_result

end StageHistory
end Hilbert16.CleanRoom
