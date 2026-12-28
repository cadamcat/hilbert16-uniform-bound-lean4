import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetainedAnchorPositions
import Hilbert16.CleanRoom.Transport
/-! # Anchors kept at places on which the later corrections vanish

A point correction moves the selected anchors by its offset and leaves the
inputs in place. When every correction from some stage on has zero offset at a
set of places closed under the instructions, the anchors of that stage are read
at these places at every later stage exactly as the later anchors. This is the
case of a correction of added inputs in the front run of a start: the corrections
after it keep the added inputs, so the added inputs of every later stage carry
their final values. Source: `05-elimination.tex:138–155,334–378,387–401`,
`04-calculus.tex:1109–1135`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem InputPlace.read_add {n k : ℕ} (i : InputPlace) (x y : Space (n + k)) :
    i.read (x + y) = i.read x + i.read y := by
  cases i with
  | ordinary l =>
    simp only [InputPlace.read]
    split_ifs <;> simp
  | free l =>
    simp only [InputPlace.read]
    split_ifs <;> simp

namespace StageChain

variable {Tag₀ : Type} {m₀ k₀ n₀ m k : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {free : Fin k₀ ↪o Fin k}

/-- Every point correction at an instruction index at least `L` has zero offset
at each place of `S`. -/
def ZeroAfter (L : ℕ) (S : InputPlace → Prop) : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Prop
  | _, _, _, _, _, _, .start _ _ => True
  | _, _, _, _, _, _, .absorb H _ _ _ _ _ _ => H.ZeroAfter L S
  | _, _, _, _, _, _, .move H _ _ _ => H.ZeroAfter L S
  | _, _, _, _, _, _, .implicit H _ _ _ _ _ _ _ => H.ZeroAfter L S
  | _, n, _, _, _, _, .adjust H offset _ _ _ =>
      H.ZeroAfter L S ∧
        (L ≤ H.path.length → ∀ a (i : InputPlace), S i → InputPlace.read (n := n) (k := k) i (offset a) = 0)
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.ZeroAfter L S
  | _, _, _, _, _, _, .subsequence H _ _ => H.ZeroAfter L S

end StageChain

namespace Endpoint

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V E : Endpoint source}

/-- The anchors of an earlier stage are read at the places of `S` as the later
anchors, along the instructions. -/
def AnchorRetainedOn (U E : Endpoint source) (xs : List Instruction) (S : InputPlace → Prop) : Prop :=
  ∃ h : U.Earlier E, ∀ i j, Follows Instruction.keeps xs i j → S i → i.valid U.n U.k →
    j.valid E.n E.k ∧ ∀ a, i.read (U.anchors.point (U.indexAt E h a)) = j.read (E.anchors.point a)

theorem AnchorRetainedOn.refl (E : Endpoint source) (S : InputPlace → Prop) :
    E.AnchorRetainedOn E [] S := by
  let h : E.Earlier E := Or.inl rfl
  refine ⟨h,?_⟩
  intro i j same _ valid
  change i = j at same
  subst j
  rw [indexAt_refl h]
  exact ⟨valid,fun _ => rfl⟩

private theorem follows_closed {S : InputPlace → Prop} : ∀ (xs : List Instruction),
    (∀ ins ∈ xs, ∀ i j, ins.keeps i j → S i → S j) →
      ∀ i j, Follows Instruction.keeps xs i j → S i → S j
  | [], _, i, j, h, hi => by
    change i = j at h
    subst h
    exact hi
  | c :: cs, closed, i, j, ⟨l, hl, rest⟩, hi =>
    follows_closed cs (fun ins mem => closed ins (List.mem_cons_of_mem _ mem)) l j rest
      (closed c List.mem_cons_self i l hl hi)

theorem AnchorRetainedOn.append {S : InputPlace → Prop} {xs : List Instruction}
    (old : U.AnchorRetainedOn V xs S) (closed : ∀ ins ∈ xs, ∀ i j, ins.keeps i j → S i → S j)
    {ins : Instruction} (last : V.Earlier E)
    (read : ∀ i j, ins.keeps i j → S i → i.valid V.n V.k → j.valid E.n E.k ∧
      ∀ a, i.read (V.anchors.point (V.indexAt E last a)) = j.read (E.anchors.point a)) :
    U.AnchorRetainedOn E (xs ++ [ins]) S := by
  obtain ⟨prior,through⟩ := old
  refine ⟨prior.trans last,?_⟩
  intro i j path hi valid
  obtain ⟨l,hil,hlj⟩ := (follows_append _ _ _ _ _).mp path
  obtain ⟨middle,eq₁⟩ := through i l hil hi valid
  have hl := follows_closed xs closed i l hil hi
  obtain ⟨ok,eq₂⟩ := read l j ((follows_single _ _ _ _).mp hlj) hl middle
  rw [indexAt_trans prior last]
  exact ⟨ok,fun a => (eq₁ _).trans (eq₂ a)⟩

/-- Every earlier stage at whose length `Z` holds, and after which `S` is closed
under the instructions, keeps the places of `S` of its anchors. -/
def AnchorSuffixesOn (E : Endpoint source) (S : InputPlace → Prop) (Z : ℕ → Prop) : Prop :=
  ∀ D : Endpoint source, D.Earlier E → Z D.instructions.length →
    (∀ ins ∈ E.instructions.drop D.instructions.length, ∀ i j, ins.keeps i j → S i → S j) →
    D.AnchorRetainedOn E (E.instructions.drop D.instructions.length) S

/-- The suffix statement for one appended instruction. -/
theorem AnchorSuffixesOn.append {S : InputPlace → Prop} {Z Z' : ℕ → Prop}
    (old : V.AnchorSuffixesOn S Z')
    (ins : Instruction) (f : Space (E.n+E.k) → Space (V.n+V.k)) (s : ℕ → ℕ)
    (path : E.path = Position.append V V.path ins f s)
    (down : ∀ L, Z L → Z' L)
    (read : ∀ L, Z L → L ≤ V.instructions.length → ∀ i j, ins.keeps i j → S i → i.valid V.n V.k →
      j.valid E.n E.k ∧ ∀ a, i.read (V.anchors.point (s a)) = j.read (E.anchors.point a)) :
    E.AnchorSuffixesOn S Z := by
  obtain ⟨last,_,clock⟩ := at_last_step path
  intro D h zero closed
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rw [List.drop_length]
    exact .refl _ S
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
  rw [appended,List.drop_append_of_le_length le] at closed ⊢
  have closedV : ∀ ins' ∈ V.instructions.drop p.before.instructions.length, ∀ i j,
      ins'.keeps i j → S i → S j := fun ins' mem => closed ins' (List.mem_append_left _ mem)
  exact (old _ prior (down _ zero) closedV).append closedV last (clock.symm ▸ read _ zero le)

set_option backward.isDefEq.respectTransparency false in
/-- The places of `S` of the anchors of every earlier stage are those of the
final anchors, once every later correction vanishes at `S`. -/
theorem anchorRetainedOn_suffixes (E : Endpoint source) (S : InputPlace → Prop) :
    E.AnchorSuffixesOn S (fun L => E.history.chain.ZeroAfter L S) := by
  rcases E with ⟨Tag,m,k,n,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.AnchorSuffixesOn S (fun L => H.ZeroAfter L S)
  induction H with
  | start O h =>
    intro D earlier _ _
    rcases earlier with rfl | ⟨p,hp,_⟩
    · rw [List.drop_length]
      exact .refl _ S
    · change p ∈ ([] : List (Position _ _)) at hp
      cases hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id s rfl (fun _ h => h) (fun _ _ _ i j h _ ok' => ?_)
    change i = j at h
    subst h
    exact ⟨ok',fun _ => rfl⟩
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input _) id rfl (fun _ h => h) (fun _ _ _ => ?_)
    rw [show (H.move M ok points).endpoint.anchors.point = M.sample _ _ from points.choose_spec]
    intro i j h _ valid
    exact M.anchorReads _ i j h valid
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ along ih =>
    refine ih.append (.solve b u idx) _ s rfl (fun _ h => h) (fun _ _ _ => ?_)
    change ∀ i j, (Instruction.solve b u idx).keeps i j → S i → i.valid _ _ → j.valid _ _ ∧
      ∀ a, i.read (B.point (s a)) = j.read (along.choose.point a)
    rw [along.choose_spec]
    intro i j h _ valid
    exact Instruction.anchorReads_solve b u idx B.point s i j h valid
  | @adjust _ _ _ _ Y B H offset _ _ ok ih =>
    refine ih.append .adjust id id rfl (fun _ h => h.1) (fun L zero le => ?_)
    intro i j h hS valid
    change i = j at h
    subst j
    refine ⟨valid,fun a => ?_⟩
    change i.read (B.point a) = i.read (ok.choose.point a)
    rw [ok.choose_spec]
    show i.read (B.point a) = i.read (B.point a + offset a)
    have le' : L ≤ H.path.length := by
      have h' := le
      simp only [Endpoint.instructions,List.length_map] at h'
      exact h'
    rw [InputPlace.read_add,zero.2 le' a i hS,add_zero]
  | narrow H U W h points ih =>
    refine ih.append (.narrow U W) id id rfl (fun _ h => h) (fun _ _ _ i j h _ ok' => ?_)
    change i = j at h
    subst h
    exact ⟨ok',fun _ => rfl⟩
  | subsequence H s _ ih =>
    refine ih.append .select id s rfl (fun _ h => h) (fun _ _ _ i j h _ ok' => ?_)
    change i = j at h
    subst h
    exact ⟨ok',fun _ => rfl⟩

/-- A place of `S` kept along the instructions reads the earlier anchor at the
pulled-back later anchor, once every later correction vanishes at `S`. -/
theorem Earlier.input_anchor_on (h : U.Earlier E) {S : InputPlace → Prop} (i : InputPlace) (hi : S i)
    (valid : i.valid U.n U.k) (zero : E.history.chain.ZeroAfter U.instructions.length S)
    (closed : ∀ ins ∈ E.instructions.drop U.instructions.length, ∀ i j, ins.keeps i j → S i → S j)
    (kept : Follows Instruction.keeps (E.instructions.drop U.instructions.length) i i) (a : ℕ) :
    i.read (U.inputAt E h (E.anchors.point a)) = i.read (U.anchors.point (U.indexAt E h a)) := by
  obtain ⟨g,_,rel⟩ := E.retained_suffixes U h
  obtain ⟨g',rel'⟩ := E.anchorRetainedOn_suffixes S U h zero closed
  exact ((rel i i kept valid).2 _).trans ((rel' i i kept hi valid).2 a).symm

#print axioms InputPlace.read_add
#print axioms anchorRetainedOn_suffixes
#print axioms Earlier.input_anchor_on

end Endpoint

end Hilbert16.CleanRoom
