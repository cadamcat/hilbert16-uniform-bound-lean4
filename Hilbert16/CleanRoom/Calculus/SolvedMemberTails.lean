import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedMemberNodes
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The parts of the old items of a member and the demands kept for them

The old items of a new member fall into parts: those of the member itself at all bands, and those of each of its transitions at its own
band and of each of its labels and uses. The owning symbols of the context are read at tail requests fixed for each part before the
answer. Their demands ask items kept for the part at the context member, and the part names a ball about the ordinary point inside the
rooms of the demands; a member whose closed room lies in its named neighbourhoods then has its room inside them. A tail request fixed
before the ceiling, with the controls of a member put in, keeps its growth extension.
Source: `03-separation.tex:91–112,132–147,1107–1115`; `04-calculus.tex:46–77,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k q v : ℕ} {b : Space n}

/-- The demands of a request ask only the items of an item set, no normalizations and no named domains, and its smaller room
contains the ball of one radius of the item set. -/
structure DemandKept {N : ℕ} {c : Space N} (I : ItemSet m) (D : PacketRequest m N k c) : Prop where
  labels : D.labels ⊆ I.labels
  uses : ∀ y ∈ D.domainUses, y ∈ I.uses
  transitions : ∀ t ∈ D.transitions, t ∈ I.transitions
  normalizations : D.normalizations = ∅
  requirements : D.ordinaryDomainRequirements = []
  room : ∃ ρ ∈ I.radii, Metric.ball (fun j => (c j : ℂ)) ρ ⊆ D.ordinary.smaller

theorem ItemSet.In'.trans_in {I I' : ItemSet m} {N : ℕ} {c : Space N} {Q : PacketRequest m N k c} (h : I.In' I') (h' : I'.In Q) :
    I.In Q :=
  ⟨h.labels.trans h'.labels, fun y hy => h'.uses y (h.uses y hy), fun t ht => h'.transitions t (h.transitions t ht),
    fun ρ hρ => h'.radii ρ (h.radii ρ hρ)⟩

section Kept

variable {N : ℕ} {c : Space N} {I : ItemSet m} {D Q W : PacketRequest m N k c}

/-- A demand kept by an item set lies among the demands of a request with its items and words. -/
theorem DemandKept.demandsIn (h : DemandKept I D) (inQ : I.In Q) (words : D.derivatives ⊆ Q.derivatives) : DemandsIn D Q :=
  ⟨h.labels.trans inQ.labels, words, fun y hy => inQ.uses y (h.uses y hy), fun t ht => inQ.transitions t (h.transitions t ht),
    by rw [h.normalizations]; exact Finset.empty_subset _, fun A hA => by rw [h.requirements] at hA; exact (List.not_mem_nil hA).elim⟩

/-- A request whose closed room lies in its named neighbourhoods of the ordinary point and which contains the items of an item set has
its room inside that of every demand which the item set keeps. -/
theorem DemandKept.room_in (h : DemandKept I D) (inQ : I.In Q) (inW : DemandsIn Q W)
    (roomIn : ∀ U ∈ W.ordinaryDomainRequirements, U ∈ nhds (fun j => (c j : ℂ)) → closure W.ordinary.larger ⊆ U) :
    W.ordinary.smaller ⊆ D.ordinary.smaller ∧ W.ordinary.larger ⊆ D.ordinary.larger := by
  obtain ⟨ρ, hρ, ball⟩ := h.room
  have named : Metric.ball (fun j => (c j : ℂ)) ρ ∈ W.ordinaryDomainRequirements := inW.named _ (inQ.radii ρ hρ)
  have inside := roomIn _ named (Metric.ball_mem_nhds _ (I.radii_pos ρ hρ))
  have wide (r : OrdinaryRoom N c) : r.smaller ⊆ r.larger := fun _ h => r.closure_inside (subset_closure h)
  have larger : W.ordinary.larger ⊆ D.ordinary.smaller := subset_closure.trans (inside.trans ball)
  exact ⟨(wide W.ordinary).trans larger, larger.trans (wide D.ordinary)⟩

end Kept

/-- A growth extension is kept when the side weight, the angles and the backstep of a member are put into both requests. -/
theorem growthExtension_withCeilingOf {L R : PacketRequest m n k b} (h : L.GrowthExtension R) (W : PacketRequest m n k b) :
    (withCeilingOf L W).GrowthExtension (withCeilingOf R W) := by
  obtain ⟨⟨hl, hj, hd, hu, -, -, ht, hn, hjet, htay, -, hs, hlg, hnamed⟩, joins, words, -, norms, jet, taylor, -, buffers, safe,
    collar⟩ := h
  exact ⟨⟨hl, hj, hd, hu, le_rfl, fun _ => le_rfl, ht, hn, hjet, htay, le_rfl, hs, hlg, hnamed⟩, joins, words, rfl, norms, jet,
    taylor, rfl, buffers, safe, collar⟩

/-- The parts of the old items of a member: those of the member itself at all bands, those of each transition at its own band, and
those of each label and use without bands. -/
def partsOf (O : OldItemsOf m q) {n₁ : ℕ} {b₁ : Space n₁} (Wi : PacketRequest m n₁ k b₁) :
    List (Finset (OldItem m q) × List (Bool × Fin m)) :=
  (O.base, allBands m) :: (Wi.transitions.map (fun τ => (O.transition τ, [(τ.sign, τ.band)])) ++
    Wi.labels.toList.map (fun z => (O.label z, [])) ++ Wi.domainUses.map (fun w => (O.use w, [])))

/-- Every old item of the items of a member lies in a part. -/
theorem exists_part_of_mem_all {O : OldItemsOf m q} {n₁ : ℕ} {b₁ : Space n₁} {Wi : PacketRequest m n₁ k b₁} {o : OldItem m q}
    (h : o ∈ O.all Wi) : ∃ P ∈ partsOf O Wi, o ∈ P.1 := by
  classical
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨_, List.mem_cons_self .., h⟩
      · obtain ⟨t, ht, h⟩ := Finset.mem_biUnion.mp h
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨t, List.mem_toFinset.mp ht, rfl⟩))), h⟩
    · obtain ⟨z, hz, h⟩ := Finset.mem_biUnion.mp h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩))), h⟩
  · obtain ⟨w, hw, h⟩ := Finset.mem_biUnion.mp h
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_toFinset.mp hw, rfl⟩)), h⟩

/-- Every transition of an owning symbol which the nodes of a member read is asked by the old items of one part at its bands. -/
theorem exists_part_of_mem_ask {β : MemberNode m → OldItem m q → ℝ} {O : OldItemsOf m q} {n₁ : ℕ} {b₁ : Space n₁}
    {Wi : PacketRequest m n₁ k b₁} {j : Fin m} {i : Fin q} {im : Bool} {τ : TransitionRequest m}
    (h : τ ∈ memberSymbolAsk β O Wi j i im) : ∃ P ∈ partsOf O Wi, τ ∈ symbolTransitions (nodeBudgets β) P.1 j i im P.2 := by
  rcases List.mem_append.mp h with h | h
  · exact ⟨_, List.mem_cons_self .., h⟩
  · obtain ⟨tr, htr, h⟩ := List.mem_flatMap.mp h
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨tr, htr, rfl⟩))), h⟩

section Parts

variable {Tag : Type} {F : FlagSignature m k} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P} (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (clean : Bool) (e : Fin v) (equation : Fin q → Fin v) (ctx : Fin v)
  (symbolSet : Finset (OldItem m q) → List (Bool × Fin m) → ItemSet m) (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ)
  (O : OldItemsOf m q) (free : ∀ T, (symbolSet T []).transitions = [])
  (band : ∀ T (t : TransitionRequest m), ∀ t' ∈ (symbolSet T [(t.sign, t.band)]).transitions, t'.band = t.band)
  (Wi : PacketRequest m n k b) (d : ℕ) {n₀ : ℕ} {b₀ : Space n₀} (room : OrdinaryRoom n₀ b₀)

/-- The request of kept items asks at every old member the old item set of every part. -/
theorem part_in {Pt : Finset (OldItem m q) × List (Bool × Fin m)} (hP : Pt ∈ partsOf O Wi) (x : Fin v) :
    (oldItemSet symbols C clean e equation ctx symbolSet β Pt.1 Pt.2 x).In
      (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room x) := by
  rcases List.mem_cons.mp hP with rfl | hP
  · exact ofOld_base_in symbols C clean e equation ctx symbolSet β O free band Wi d room x
  · rcases List.mem_append.mp hP with hP | hP
    · rcases List.mem_append.mp hP with hP | hP
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hP
        exact MemberKept.request_In _ Wi d room x (Or.inr (Or.inl ⟨t, ht, rfl⟩))
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hP
        exact ofOld_label_in symbols C clean e equation ctx symbolSet β O free band Wi d room (Finset.mem_toList.mp hz) x
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hP
      exact MemberKept.request_In _ Wi d room x (Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩)))

/-- The request of kept items asks at the context member the symbol items of every part. -/
theorem symbols_in {Pt : Finset (OldItem m q) × List (Bool × Fin m)} (hP : Pt ∈ partsOf O Wi) :
    (symbolSet Pt.1 Pt.2).In
      (MemberKept.request (MemberKept.ofOld symbols C clean e equation ctx symbolSet β O free band) Wi d room ctx) :=
  (symbols_of_eq symbols C clean e equation ctx symbolSet β rfl).trans_in
    (part_in symbols C clean e equation ctx symbolSet β O free band Wi d room hP ctx)

end Parts

#print axioms DemandKept.room_in
#print axioms symbols_in

end Hilbert16.CleanRoom.Series
