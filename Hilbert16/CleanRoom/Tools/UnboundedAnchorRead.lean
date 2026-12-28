import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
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
import Hilbert16.CleanRoom.FloorSelection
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
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Transport
/-! # Exact retained anchor coordinates without corrections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Move

/-- A retained row of a move is read identically at the two
corresponding anchors, even across a zero section. -/
theorem read_sample {n l k : ℕ} {b : Space n} {c : Space l}
    (M : Move b c) (x : ℕ → Space (n+k)) {i j : InputPlace}
    (keep : M.instruction.keeps i j) (valid : i.valid n k) :
    j.valid l k ∧ ∀ a, i.read (x a) = j.read (M.sample k x a) := by
  cases M with
  | affine b c L =>
    obtain ⟨ok,eq⟩ := Instruction.reads_affine (k := k) b c L i j keep valid
    exact ⟨ok,fun a => (input_sample_affine b c L x a) ▸ eq _⟩
  | passive b r u conv =>
    obtain ⟨ok,eq⟩ := Instruction.reads_passive (k := k) r i j keep valid
    exact ⟨ok,fun a => (input_sample_passive b r u conv x a) ▸ eq _⟩
  | «section» n =>
    obtain ⟨ret,rfl⟩ := keep
    cases i with
    | ordinary j =>
      change j < l at ret
      change j < l+1 at valid
      refine ⟨ret,fun a => ?_⟩
      simp only [InputPlace.read,dite_eq_left valid,dite_eq_left ret,Move.sample,Move.remove,Fin.append_left]
      rfl
    | free j =>
      change j < k at valid
      refine ⟨valid,fun a => ?_⟩
      simp only [InputPlace.read,dite_eq_left valid,Move.sample,Move.remove,Fin.append_right]

end Move

namespace Endpoint

variable {U V E : Endpoint source}

/-- A single instruction preserves the reading of a retained position
at the corresponding anchors, using its own selected clock. -/
def AnchorReads (U V : Endpoint source) (i : Instruction) (s : ℕ → ℕ) : Prop :=
  ∀ x y, i.keeps x y → x.valid U.n U.k →
    y.valid V.n V.k ∧ ∀ a, x.read (U.anchors.point (s a)) = y.read (V.anchors.point a)

/-- Retained positions along a finite history have equal readings at
the actual indices of the anchors. -/
def RetainedAnchors (U E : Endpoint source) (xs : List Instruction) : Prop :=
  ∃ h : U.Earlier E, ∀ i j, Follows Instruction.keeps xs i j → i.valid U.n U.k →
    j.valid E.n E.k ∧ ∀ a, i.read (U.anchors.point (U.indexAt E h a)) = j.read (E.anchors.point a)

theorem RetainedAnchors.refl (E : Endpoint source) : E.RetainedAnchors E [] := by
  refine ⟨Or.inl rfl,?_⟩
  intro i j eq valid
  change i = j at eq
  subst j
  exact ⟨valid,fun a => by simp [indexAt]⟩

theorem RetainedAnchors.append {xs : List Instruction} (old : U.RetainedAnchors V xs)
    {ins : Instruction} (last : V.Earlier E) (read : V.AnchorReads E ins (V.indexAt E last)) :
    U.RetainedAnchors E (xs ++ [ins]) := by
  obtain ⟨prior,through⟩ := old
  refine ⟨prior.trans last,?_⟩
  intro i j path valid
  obtain ⟨l,hi,hj⟩ := (follows_append _ _ _ _ _).mp path
  obtain ⟨middle,eq₁⟩ := through i l hi valid
  obtain ⟨ok,eq₂⟩ := read l j ((follows_single _ _ _ _).mp hj) middle
  rw [indexAt_trans prior last]
  exact ⟨ok,fun a => (eq₁ _).trans (eq₂ a)⟩

/-- Every suffix without coordinate adjustment retains the anchor
readings of the positions retained by its instructions. -/
def RetainedAnchorSuffixes (E : Endpoint source) : Prop :=
  ∀ U : Endpoint source, U.Earlier E →
    (∀ i ∈ E.instructions.drop U.instructions.length, i ≠ .adjust) →
    U.RetainedAnchors E (E.instructions.drop U.instructions.length)

theorem RetainedAnchorSuffixes.append (old : V.RetainedAnchorSuffixes)
    (ins : Instruction) (f : Space (E.n+E.k) → Space (V.n+V.k)) (s : ℕ → ℕ)
    (path : E.path = Position.append V V.path ins f s)
    (read : ins ≠ .adjust → V.AnchorReads E ins s) : E.RetainedAnchorSuffixes := by
  obtain ⟨last,_,clock⟩ := at_last_step path
  intro D h no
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
  rw [appended,List.drop_append_of_le_length le] at no ⊢
  have before := old _ prior (fun i hi => no i (List.mem_append_left _ hi))
  exact before.append last (clock.symm ▸ read (no ins (List.mem_append_right _ (by simp))))

set_option backward.isDefEq.respectTransparency false in
theorem retained_anchor_suffixes (E : Endpoint source) : E.RetainedAnchorSuffixes := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.RetainedAnchorSuffixes
  induction H with
  | start O h =>
    intro U earlier no
    rcases earlier with rfl | ⟨p,hp,_⟩
    · rw [List.drop_length]
      exact .refl _
    · change p ∈ ([] : List (Position _ _)) at hp
      cases hp
  | @absorb _ _ d _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id s rfl (fun _ i j keep valid => ?_)
    change i = j at keep
    subst j
    exact ⟨valid,fun _ => rfl⟩
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    refine ih.append M.instruction (M.input _) id rfl (fun _ i j keep valid => ?_)
    have read := M.read_sample (k := K) B.point keep valid
    refine ⟨read.1,fun a => ?_⟩
    change i.read (B.point a) = j.read (points.choose.point a)
    rw [points.choose_spec]
    exact read.2 a
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    refine ih.append (.solve b u idx) J.input s rfl (fun _ i j keep valid => ?_)
    have reads (a : ℕ) := Instruction.reads_solve b u idx
      (fun _ => Stage.graphState (B.point (s a))) i j keep valid
    refine ⟨(reads 0).1,fun a => ?_⟩
    change i.read (B.point (s a)) = j.read (along.choose.point a)
    rw [along.choose_spec]
    simpa only [Stage.graphInput_erase] using (reads a).2 (eraseGraphState (B.point (s a)))
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun h => False.elim (h rfl))
  | narrow H U W h _ ih =>
    refine ih.append (.narrow U W) id id rfl (fun _ i j keep valid => ?_)
    change i = j at keep
    subst j
    exact ⟨valid,fun _ => rfl⟩
  | subsequence H s _ ih =>
    refine ih.append .select id s rfl (fun _ i j keep valid => ?_)
    change i = j at keep
    subst j
    exact ⟨valid,fun _ => rfl⟩

end Endpoint

#print axioms Move.read_sample
#print axioms Endpoint.retained_anchor_suffixes

end Hilbert16.CleanRoom
