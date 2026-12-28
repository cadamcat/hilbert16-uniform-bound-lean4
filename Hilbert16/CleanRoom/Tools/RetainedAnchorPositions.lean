import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Retained coordinates of the anchors before and after a solve

A regular substitution may correct the solved coordinate. Every
retained ordinary coordinate and every free coordinate is still
exactly the one on the earlier anchor selected by the solve.
Explicit corrections of a reference sequence require a separate
estimate. Source: `05-elimination.tex:35–58,383–400,710–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Instruction

/-- The selected sequence after an instruction retains each
independent coordinate in its specified position. -/
def AnchorReads {n k l k' : ℕ} (ins : Instruction) (x : ℕ → Space (n+k))
    (y : ℕ → Space (l+k')) (s : ℕ → ℕ) : Prop :=
  ∀ i j, ins.keeps i j → i.valid n k → j.valid l k' ∧
    ∀ a, i.read (x (s a)) = j.read (y a)

theorem anchorReads_id {n k : ℕ} {ins : Instruction} (x : ℕ → Space (n+k)) (s : ℕ → ℕ)
    (eq : ∀ i j, ins.keeps i j → i = j) : ins.AnchorReads x (x ∘ s) s := by
  intro i j h ok
  obtain rfl := eq i j h
  exact ⟨ok,fun _ => rfl⟩

end Instruction

namespace Move

variable {n l k : ℕ} {b : Space n} {c : Space l}

theorem anchorReads (M : Move b c) (x : ℕ → Space (n+k)) :
    M.instruction.AnchorReads x (M.sample k x) id := by
  intro i j h ok
  cases M with
  | affine b c L =>
    obtain ⟨valid,eq⟩ := Instruction.reads_affine (k := k) b c L i j h ok
    refine ⟨valid,fun a => ?_⟩
    have read := eq (Move.sample k (.affine b c L) x a)
    rw [show (affinePacketInput k b c L) (Move.sample k (.affine b c L) x a) = x a from Move.input_sample_affine b c L x a] at read
    exact read
  | passive b r u conv =>
    obtain ⟨valid,eq⟩ := Instruction.reads_passive (k := k) r i j h ok
    refine ⟨valid,fun a => ?_⟩
    have read := eq (Move.sample k (.passive b r u conv) x a)
    rw [show passiveInputProjection _ _ k (Move.sample k (.passive b r u conv) x a) = x a from Move.input_sample_passive b r u conv x a] at read
    exact read
  | «section» _ =>
    obtain ⟨keep,rfl⟩ := h
    cases i with
    | ordinary j =>
      change j < l at keep
      change j < l+1 at ok
      refine ⟨keep,fun a => ?_⟩
      simp only [InputPlace.read,dite_eq_left keep,dite_eq_left ok,Move.sample,Move.remove,id_eq]
      change x a (Fin.castAdd k (⟨j,ok⟩ : Fin (l+1))) = _
      rw [Fin.append_left]
      rfl
    | free j =>
      change j < k at ok
      refine ⟨ok,fun a => ?_⟩
      simp only [InputPlace.read,dite_eq_left ok,Move.sample,Move.remove,id_eq]
      change x a (Fin.natAdd (l+1) (⟨j,ok⟩ : Fin k)) = _
      rw [Fin.append_right]

end Move

namespace Instruction

variable {n k q d : ℕ}

theorem anchorReads_solve (b : Space n) (u : Space q) (idx : Fin q → Fin (d+1))
    (x : ℕ → Space ((n+q)+k)) (s : ℕ → ℕ) :
    (solve b u idx).AnchorReads x (fun a => eraseGraphState (x (s a))) s := by
  intro i j h ok
  obtain ⟨ret,rfl⟩ := h
  cases i with
  | ordinary j =>
    change j < n at ret
    change j < n+q at ok
    refine ⟨ret,fun a => ?_⟩
    simp only [InputPlace.read,dite_eq_left ret,dite_eq_left ok,eraseGraphState]
    rw [Fin.append_left]
    rfl
  | free j =>
    change j < k at ok
    refine ⟨ok,fun a => ?_⟩
    simp only [InputPlace.read,dite_eq_left ok,eraseGraphState]
    rw [Fin.append_right]

end Instruction

namespace Endpoint

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V E : Endpoint source}

/-- Retention at the actual selected anchors, including their clock. -/
def AnchorRetained (U E : Endpoint source) (xs : List Instruction) : Prop :=
  ∃ h : U.Earlier E, ∀ i j, Follows Instruction.keeps xs i j → i.valid U.n U.k →
    j.valid E.n E.k ∧ ∀ a, i.read (U.anchors.point (U.indexAt E h a)) = j.read (E.anchors.point a)

theorem AnchorRetained.refl (E : Endpoint source) : E.AnchorRetained E [] := by
  let h : E.Earlier E := Or.inl rfl
  refine ⟨h,?_⟩
  intro i j same valid
  change i = j at same
  subst j
  rw [indexAt_refl h]
  exact ⟨valid,fun _ => rfl⟩

theorem AnchorRetained.append {xs : List Instruction} (old : U.AnchorRetained V xs)
    {ins : Instruction} (last : V.Earlier E)
    (read : ins.AnchorReads V.anchors.point E.anchors.point (V.indexAt E last)) :
    U.AnchorRetained E (xs ++ [ins]) := by
  obtain ⟨prior,through⟩ := old
  refine ⟨prior.trans last,?_⟩
  intro i j path valid
  obtain ⟨l,hi,hj⟩ := (follows_append _ _ _ _ _).mp path
  obtain ⟨middle,eq₁⟩ := through i l hi valid
  obtain ⟨ok,eq₂⟩ := read l j ((follows_single _ _ _ _).mp hj) middle
  rw [indexAt_trans prior last]
  exact ⟨ok,fun a => (eq₁ _).trans (eq₂ a)⟩

def AnchorRetainedSuffixes (E : Endpoint source) : Prop :=
  ∀ U : Endpoint source, U.Earlier E →
    .adjust ∉ E.instructions.drop U.instructions.length →
      U.AnchorRetained E (E.instructions.drop U.instructions.length)

theorem AnchorRetainedSuffixes.append (old : V.AnchorRetainedSuffixes)
    (ins : Instruction) (f : Space (E.n+E.k) → Space (V.n+V.k)) (s : ℕ → ℕ)
    (path : E.path = Position.append V V.path ins f s)
    (read : ins ≠ .adjust → ins.AnchorReads V.anchors.point E.anchors.point s) : E.AnchorRetainedSuffixes := by
  obtain ⟨last,_,clock⟩ := at_last_step path
  intro D h noAdjust
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rw [List.drop_length]
    exact .refl _
  have prior : p.before.Earlier V := by
    rw [path,Position.append,List.mem_append] at hp
    rcases hp with earlier | final
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp earlier
      exact before_earlier hq
    · obtain rfl := List.mem_singleton.mp final
      exact Or.inl rfl
  have le : p.before.instructions.length ≤ V.instructions.length := by
    simp only [instructions,List.length_map]
    rcases prior with same | ⟨q,hq,he⟩
    · rw [same]
    · rw [← he]
      exact (V.ordered.length_before hq).le
  have appended : E.instructions = V.instructions ++ [ins] := by
    simp [instructions,path,Position.append,Function.comp_def]
  rw [appended,List.drop_append_of_le_length le] at noAdjust ⊢
  have first : .adjust ∉ V.instructions.drop p.before.instructions.length := fun h => noAdjust (List.mem_append_left _ h)
  have lastNot : ins ≠ .adjust := by
    intro eq
    exact noAdjust (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
  exact (old _ prior first).append last (clock.symm ▸ read lastNot)

/-- The retained coordinates of a suffix without explicit point
correction agree at the indexed anchors. -/
theorem anchorRetainedSuffixes (E : Endpoint source) : E.AnchorRetainedSuffixes := by
  rcases E with ⟨Tag,m,k,n,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.AnchorRetainedSuffixes
  induction H with
  | start O h =>
    intro U earlier _
    rcases earlier with rfl | ⟨p,hp,_⟩
    · rw [List.drop_length]; exact .refl _
    · change p ∈ ([] : List (Position _ _)) at hp
      cases hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ => Instruction.anchorReads_id B.point s (fun _ _ h => h))
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input _) id rfl (fun _ => ?_)
    rw [show (H.move M ok points).endpoint.anchors.point = M.sample _ _ from points.choose_spec]
    exact M.anchorReads _
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl (fun _ => ?_)
    change (Instruction.solve b u idx).AnchorReads B.point along.choose.point s
    rw [along.choose_spec]
    exact Instruction.anchorReads_solve b u idx B.point s
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun no => (no rfl).elim)
  | narrow H U W h points ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => Instruction.anchorReads_id _ id (fun _ _ h => h))
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl (fun _ => Instruction.anchorReads_id _ s (fun _ _ h => h))

/-- Read any retained coordinate at an actual later anchor. -/
theorem Earlier.anchor_retained (h : U.Earlier E) (i : InputPlace)
    (valid : i.valid U.n U.k) (noAdjust : .adjust ∉ E.instructions.drop U.instructions.length)
    (kept : Follows Instruction.keeps (E.instructions.drop U.instructions.length) i i) (a : ℕ) :
    i.read (U.anchors.point (U.indexAt E h a)) = i.read (E.anchors.point a) := by
  obtain ⟨g,rel⟩ := E.anchorRetainedSuffixes U h noAdjust
  exact (rel i i kept valid).2 a

/-- The actual pulled-back hit equals the earlier selected anchor in
all positions retained by the instructions. -/
theorem Earlier.input_anchor_retained (h : U.Earlier E) (i : InputPlace)
    (valid : i.valid U.n U.k) (noAdjust : .adjust ∉ E.instructions.drop U.instructions.length)
    (kept : Follows Instruction.keeps (E.instructions.drop U.instructions.length) i i) (a : ℕ) :
    i.read (U.inputAt E h (E.anchors.point a)) = i.read (U.anchors.point (U.indexAt E h a)) := by
  obtain ⟨g,_,rel⟩ := E.retained_suffixes U h
  exact ((rel i i kept valid).2 _).trans (h.anchor_retained i valid noAdjust kept a).symm

end Endpoint

#print axioms Move.anchorReads
#print axioms Instruction.anchorReads_solve
#print axioms Endpoint.Earlier.anchor_retained
#print axioms Endpoint.Earlier.input_anchor_retained

end Hilbert16.CleanRoom
