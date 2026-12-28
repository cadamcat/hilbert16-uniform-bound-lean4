import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A named scalar added on the refined chart

The new name does not replace any retained slot. The common real
comparison, the signed arrays of the old names and their actual
chronological positions remain valid after the store's own tail.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–659,870–898`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  (f : PacketFormula (D.d+1) D.n D.m D.k)
  (admitted : Stage.wellFormed D.slots D.anchors f)
  (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
  (can : Stage.canStore D.slots D.anchors f ok)

/-- The actual target endpoint after storing the new formula. -/
def rightStored : Endpoint source := (D.history.absorb f admitted ok pos can).endpoint

/-- The new target name is appended; every old assigned name keeps its
index. No retained coordinate embedding is changed. -/
def storeRight : Retention E (rightStored f admitted ok pos can) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := extraSlot p.slot
  zero := by
    apply Fin.ext
    change (p.slot 0).val=0
    exact congrArg Fin.val p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

def storeClock : ℕ → ℕ := fun a => a + (Stage.store_tail D.slots D.anchors f ok D.history.ready can).choose

theorem storeClock_strict : StrictMono (storeClock f ok can) := fun _ _ h => Nat.add_lt_add_right h _

/-- Every old named field retains its signed array after the one-sided
store, and the new local room can use the actual restricted stage. -/
theorem storeRight_sameStage {sub : ℕ → ℕ} (same : p.SameStage sub) :
    (p.storeRight f admitted ok pos can).SameStage (sub ∘ storeClock f ok can) := by
  let Y := rightStored f admitted ok pos can
  let out := p.storeRight f admitted ok pos can
  let s := storeClock f ok can
  have strict : StrictMono s := storeClock_strict f ok can
  have point (a : ℕ) : Y.anchors.point a=D.anchors.point (s a) := rfl
  have time (a : ℕ) : Y.index a=D.index (s a) := rfl
  refine ⟨same.1.comp strict,?_,?_,?_,?_⟩
  · exact (strict.tendsto_atTop.eventually same.2.1).mono fun a ha => by
      change p.project (Y.anchors.point a)=E.anchors.point (sub (s a))
      rw [point]
      exact ha
  · exact (strict.tendsto_atTop.eventually same.2.2.1).mono fun a ha => by
      change Y.index a=E.index (sub (s a))
      rw [time]
      exact ha
  · obtain ⟨r,hr,room⟩ := same.2.2.2.1
    obtain ⟨ρ,hρ,ordinaryRoom⟩ := Metric.isOpen_iff.mp Y.field.core.ordinaryDomain_open
      D.b Y.field.core.ordinary_contains
    refine ⟨min r ρ,lt_min hr hρ,?_⟩
    filter_upwards [strict.tendsto_atTop.eventually room] with a original
    obtain ⟨ε,hε,compare⟩ := original
    have anchor : D.field.freeInput (Y.anchors.point a) ∈ Y.field.core.freeDomain :=
      ((Y.field.core.real_domain_product _).mp (Y.anchors.admissible a)).2
    obtain ⟨δ,hδ,freeRoom⟩ := Metric.isOpen_iff.mp Y.field.core.freeDomain_open _ anchor
    refine ⟨min ε δ,lt_min hε hδ,?_⟩
    intro x hOrd hFree
    have xOrd : D.field.ordinaryInput x ∈ Y.field.core.ordinaryDomain := ordinaryRoom (mem_ball.mpr (lt_min_iff.mp hOrd).2)
    have xFree : D.field.freeInput x ∈ Y.field.core.freeDomain := freeRoom (mem_ball.mpr (lt_min_iff.mp hFree).2)
    have hx : x ∈ Y.field.core.realDomain := (Y.field.core.real_domain_product _).mpr ⟨xOrd,xFree⟩
    have close : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point (s a)))<ε := by
      rw [← point]
      exact (lt_min_iff.mp hFree).1
    obtain ⟨_,inside,input,scale,values⟩ := compare x (lt_min_iff.mp hOrd).1 close
    refine ⟨hx,inside,input,?_,?_⟩
    · intro i
      have read := Stage.store_scale D.slots D.anchors f ok can hx
      exact (congrFun read (p.node i)).trans (scale i)
    · intro i
      change (Stage.store D.slots D.anchors f ok can (p.slot i).castSucc).value x=(E.slots i).value (p.project x)
      exact (congrFun (Stage.store_value_castSucc D.slots D.anchors f ok can (p.slot i)) x).trans
        (values i)
  · intro i
    apply out.arrays_of_reindexSeries
    intro sign
    change (((Stage.stored D.slots D.anchors f ok (p.slot i).castSucc).core.tree.array sign).toHahnSeries) =
      p.reindexSeries (((E.slots i).core.tree.array sign).toHahnSeries)
    simpa only [Stage.stored,Fin.snoc_castSucc] using arrays.reindexSeries p (same.2.2.2.2 i) sign

/-- The actual new stored name is outside the image of the old scalar
embedding, and the preceding matched positions are kept. -/
theorem storeRight_chronological {sub : ℕ → ℕ} (same : p.Chronological sub) :
    (p.storeRight f admitted ok pos can).Chronological (sub ∘ storeClock f ok can) := by
  let Y := rightStored f admitted ok pos can
  let out := p.storeRight f admitted ok pos can
  let s := storeClock f ok can
  have strict : StrictMono s := storeClock_strict f ok can
  have embedded : p.EmbeddedSteps sub := by
    rcases same.2.2 with plain | extended
    · exact (show p.chronological sub from ⟨same.1,same.2.1,plain⟩).embedded
    · exact extended
  refine ⟨p.storeRight_sameStage f admitted ok pos can same.1,same.2.1,Or.inr ?_⟩
  let newStep := fun x : Position source (D.n+D.k) =>
    (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ s⟩ : Position source (D.n+D.k))
  unfold EmbeddedSteps
  change PairedPaths _ _ E.path (D.path.map newStep ++ [⟨D,.absorb f,id,s⟩])
  rw [← List.append_nil E.path]
  apply PairedPaths.append
  · rw [← List.map_id E.path]
    refine embedded.map id newStep ?_ ?_
    · intro old new receipt
      obtain ⟨g,t,stage,ins,step,slots,name,clock,maps⟩ := receipt
      refine ⟨g,t,stage,ins,step,?_,?_,?_,?_⟩
      · intro i
        obtain ⟨j,eq,val⟩ := slots i
        exact ⟨j,eq,val⟩
      · cases old.instruction <;> exact name
      · exact strict.tendsto_atTop.eventually clock
      · exact strict.tendsto_atTop.eventually maps
    · intro q quiet
      exact quiet
  · refine .quiet (.inl ?_) .nil
    refine ⟨trivial,?_⟩
    rintro ⟨i,eq⟩
    change (p.slot i).val=D.d+1 at eq
    have := (p.slot i).isLt
    omega

/-- A store retains the actual primitive ancestor. -/
theorem rightStored_first : (rightStored f admitted ok pos can).first=D.first := by
  have path : (rightStored f admitted ok pos can).path =
      Position.append D D.path (.absorb f) id (storeClock f ok can) := by
    cases D
    rfl
  unfold Endpoint.first
  rw [path]
  cases D.path <;> rfl

/-- The augmented target remains a valid retest of the old history on
its actual selected primitive comparison. -/
theorem storeRight_starts_of_retested {sub : ℕ → ℕ} (same : p.Chronological sub)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    (p.storeRight f admitted ok pos can).Starts (sub ∘ storeClock f ok can) := by
  have chron := p.storeRight_chronological f admitted ok pos can same
  refine Or.inr ⟨chron,chron.1.formulas,chron.1.leading,?_⟩
  apply Retention.firstCompared_of_primitive
  rw [rightStored_first]
  exact primitive

#print axioms storeRight_starts_of_retested

#print axioms storeRight_sameStage
#print axioms storeRight_chronological

end Hilbert16.CleanRoom.Retention
