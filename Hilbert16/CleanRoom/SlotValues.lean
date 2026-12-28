import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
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
/-! # Evaluation of a stored formula through the remaining chart changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace Position

variable {N : ℕ}

/-- The suffix evaluates every old slot and the formula stored
at this position on one and the same independent input.
Source: `05-elimination.tex:48–58,254–269,710–743`. -/
def ReadAt (p : Position source N) (x : Space N) (v : Fin (d + 1) → ℝ) : Prop :=
  p.input x ∈ p.before.field.core.realDomain ∧
  (∀ i : Fin (p.before.d + 1), ∃ j : Fin (d + 1), j.val = i.val ∧ v j = (p.before.slots i).value (p.input x)) ∧
  ∀ f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k,
    p.instruction = .absorb f →
      ∃ j : Fin (d + 1), j.val = p.before.d + 1 ∧ v j = p.before.history.value f (p.input x)

def Reads (ps : List (Position source N)) (x : Space N) (v : Fin (d + 1) → ℝ) : Prop :=
  ∀ p ∈ ps, p.ReadAt x v

theorem Reads.append {E : Endpoint source}
    {x : Space N} {v : Fin (d + 1) → ℝ}
    (i : Instruction) (g : Space N → Space (E.n + E.k)) (s : ℕ → ℕ)
    (earlier : Reads E.path (g x) (fun j => (E.slots j).value (g x)))
    (inside : g x ∈ E.field.core.realDomain)
    (keep : ∀ l : Fin (E.d + 1), ∃ j : Fin (d + 1), j.val = l.val ∧ v j = (E.slots l).value (g x))
    (fresh : ∀ f : PacketFormula (E.d + 1) E.n E.m E.k, i = .absorb f →
      ∃ j : Fin (d + 1), j.val = E.d + 1 ∧ v j = E.history.value f (g x)) :
    Reads (Position.append E E.path i g s) x v := by
  intro p hp
  rcases List.mem_append.mp hp with old | last
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
    obtain ⟨mem,slots,stored⟩ := earlier q hq
    refine ⟨mem,?_,?_⟩
    · intro l
      obtain ⟨j,hj,hv⟩ := slots l
      obtain ⟨j',hj',hv'⟩ := keep j
      exact ⟨j',hj'.trans hj,hv'.trans hv⟩
    · intro f hf
      obtain ⟨j,hj,hv⟩ := stored f hf
      obtain ⟨j',hj',hv'⟩ := keep j
      exact ⟨j',hj'.trans hj,hv'.trans hv⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨inside,keep,fresh⟩

end Position

/-- All readouts are inherited through the actual graph at a
solve, even when later steps narrow the real room.
Source: `04-calculus.tex:210–241,1068–1105`,
`05-elimination.tex:48–58,256–269`. -/
theorem StageChain.reads {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B)
    (x : Space (n + k)) (hx : x ∈ (Y 0).core.realDomain) :
    Position.Reads H.path x (fun i => (Y i).value x) := by
  induction H with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ d _ Y B H r f _ ok pos can ih =>
    have inside := (Stage.store_restriction Y B f ok r can).real_subset hx
    refine Position.Reads.append (E := H.endpoint) (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) (ih x inside) inside ?_ ?_
    · intro i
      change Fin (d + 1) at i
      refine ⟨i.castSucc,rfl,?_⟩
      change (Stage.stored Y B f ok i.castSucc).value x = (Y i).value x
      rw [Stage.stored, Fin.snoc_castSucc]
    · intro g eq
      have same : f = g := by cases eq; rfl
      subst g
      refine ⟨Fin.last _,rfl,?_⟩
      change (Stage.stored Y B f ok (Fin.last _)).value x = _
      rw [Stage.stored, Fin.snoc_last]
      exact (PacketFormula.result Y B r.1 r.2.2.1 r.2.2.2 (fun i _ => r.2.1 i) f
        (Option.some_get ok).symm).2.2.1 ((Stage.store_domain Y B f ok can 0).subset hx)
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    have inside := (M.actual Y ok 0 hx).1
    refine Position.Reads.append (E := H.endpoint) M.instruction (M.input _) id
      (ih _ inside) inside ?_ ?_
    · exact fun i => ⟨i,rfl,(M.actual Y ok i (((M.ready Y ok).2.2.2 i).symm.subset hx)).2⟩
    · intro f eq
      cases M <;> cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    have inside := (J.actual 0 hx).1
    refine Position.Reads.append (E := H.endpoint) (.solve b u idx) J.input s
      (ih _ inside) inside ?_ (fun _ eq => nomatch eq)
    exact fun i => ⟨i,rfl,(J.actual i ((J.scalar_ready.2.2.2 i).symm.subset hx)).2⟩
  | adjust H _ _ _ _ ih =>
    exact Position.Reads.append (E := H.endpoint) .adjust id id (ih x hx) hx
      (fun i => ⟨i,rfl,rfl⟩) (fun _ eq => nomatch eq)
  | narrow H U W h _ ih =>
    have inside := (h.choose 0).2.2.2 hx
    exact Position.Reads.append (E := H.endpoint) (.narrow U W) id id (ih x inside) inside
      (fun i => ⟨i,rfl,rfl⟩) (fun _ eq => nomatch eq)
  | subsequence H s _ ih =>
    exact Position.Reads.append (E := H.endpoint) .select id s (ih x hx) hx
      (fun i => ⟨i,rfl,rfl⟩) (fun _ eq => nomatch eq)

#print axioms StageChain.reads

end Hilbert16.CleanRoom
