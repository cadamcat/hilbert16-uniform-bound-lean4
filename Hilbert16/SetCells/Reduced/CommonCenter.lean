import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Partitions
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Recenter
import Hilbert16.SetCells.Reduced.TwoCenters
import Hilbert16.SetCells.Reduced.Writing
/-!
# Common centers

Finitely many reduced functions one dimension higher have, on the cylinders
of one finite cover, prepared writings that all share one center. A new
function is added to a family with a common center by the two-center
regions: on each region either the new writing or all old writings are
recentered, and graphs of the centers are collapsed.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

/-- Writings of a family on a set with one common center. -/
structure CommonWriting (P : (Space n → ℝ) → Prop) (C : Set (Space (n + 1))) {m : ℕ}
    (f : Fin m → Space (n + 1) → ℝ) where
  θ : Space n → ℝ
  hθ : P θ
  W : ∀ i, Writing P C (f i)
  hW : ∀ i, (W i).θ = θ

/-- Restriction of common writings. -/
def CommonWriting.restrict {P : (Space n → ℝ) → Prop} {C D : Set (Space (n + 1))} {m : ℕ}
    {f : Fin m → Space (n + 1) → ℝ} (W : CommonWriting P C f) (h : D ⊆ C) :
    CommonWriting P D f where
  θ := W.θ
  hθ := W.hθ
  W := fun i => (W.W i).restrict h
  hW := W.hW

/-- Restriction of a factorization. -/
def DistFactor.restrict {P : (Space n → ℝ) → Prop} {D E : Set (Space (n + 1))}
    {d : Space (n + 1) → ℝ} {θ' : Space n → ℝ} (F : DistFactor P D d θ') (h : E ⊆ D) :
    DistFactor P E d θ' :=
  { F with
    hbdd := F.hbdd.subset (image_mono h)
    hclosure := (closure_mono (image_mono h)).trans F.hclosure
    heq := fun z hz => F.heq z (h hz) }

/-- A factorization of an equal distance. -/
def DistFactor.congr {P : (Space n → ℝ) → Prop} {D : Set (Space (n + 1))}
    {d d' : Space (n + 1) → ℝ} {θ' : Space n → ℝ} (F : DistFactor P D d θ')
    (h : ∀ z ∈ D, d z = d' z) : DistFactor P D d' θ' :=
  { F with heq := fun z hz => (h z hz).symm.trans (F.heq z hz) }

section Cover

variable (hB : ReducedAlgebra (R n))
include hB

/-- A monotone property of sets holding on finitely many covering sets defined by
signs of reduced functions holds on the cylinders of a finite cover. -/
theorem cover_of_rset {Q : Set (Space (n + 1)) → Prop}
    (hmono : ∀ {S T : Set (Space (n + 1))}, T ⊆ S → Q S → Q T) {K : ℕ}
    (S : Fin K → Set (Space (n + 1))) (hS : ∀ i, RSet (R (n + 1)) (S i))
    (hcov : ∀ z, ∃ i, z ∈ S i) (hQ : ∀ i, Q (S i)) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl (R n) (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j, Q (D j) := by
  classical
  choose m D hD hSD using fun i => exists_rcyl_union hB (hS i)
  let ι := Σ i, Fin (m i)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => D (e.symm j).1 (e.symm j).2, fun j => hD _ _, fun z => ?_,
    fun j => hmono (fun w hw => by rw [hSD]; exact mem_iUnion.mpr ⟨_, hw⟩) (hQ _)⟩
  obtain ⟨i, hi⟩ := hcov z
  rw [hSD i] at hi
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  refine ⟨e ⟨i, j⟩, ?_⟩
  show z ∈ D (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2
  rw [Equiv.symm_apply_apply]
  exact hj

/-- Refining every cylinder of a cover by a finite cover of sets defined by signs. -/
theorem cover_refine {Q Q' : Set (Space (n + 1)) → Prop}
    (hmono : ∀ {S T : Set (Space (n + 1))}, T ⊆ S → Q' S → Q' T) {k : ℕ}
    {C : Fin k → Set (Space (n + 1))} (hC : ∀ i, RCyl (R n) (C i)) (hcov : ∀ z, ∃ i, z ∈ C i)
    (hQ : ∀ i, Q (C i))
    (hstep : ∀ C', RCyl (R n) C' → Q C' → ∃ (K : ℕ) (T : Fin K → Set (Space (n + 1))),
      (∀ l, RSet (R (n + 1)) (T l)) ∧ (∀ z, ∃ l, z ∈ T l) ∧ ∀ l, Q' (C' ∩ T l)) :
    ∃ (m : ℕ) (D : Fin m → Set (Space (n + 1))), (∀ j, RCyl (R n) (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j, Q' (D j) := by
  classical
  choose K T hT hTcov hTQ using fun i => hstep (C i) (hC i) (hQ i)
  let ι := Σ i, Fin (K i)
  let e := Fintype.equivFin ι
  refine cover_of_rset hB (Q := Q') hmono (fun j => C (e.symm j).1 ∩ T (e.symm j).1 (e.symm j).2)
    (fun j => (rset_succ_of_rcyl hB (hC _)).inter (hT _ _)) (fun z => ?_) (fun j => hTQ _ _)
  obtain ⟨i, hi⟩ := hcov z
  obtain ⟨l, hl⟩ := hTcov i z
  refine ⟨e ⟨i, l⟩, ?_⟩
  show z ∈ C (e.symm (e ⟨i, l⟩)).1 ∩ T (e.symm (e ⟨i, l⟩)).1 (e.symm (e ⟨i, l⟩)).2
  rw [Equiv.symm_apply_apply]
  exact ⟨hi, hl⟩

end Cover

section Merge

variable (hB : ReducedAlgebra (R n))
include hB

/-- On one region, a family with a common center and one more writing get a
common center. -/
theorem merge_region {S : Set (Space (n + 1))} {m : ℕ} {f : Fin m → Space (n + 1) → ℝ}
    {g : Space (n + 1) → ℝ} (CW : CommonWriting (R n) S f) (W' : Writing (R n) S g)
    (κ : RegionKind) :
    Nonempty (CommonWriting (R n) (S ∩ region CW.θ W'.θ κ)
      (Fin.snoc (α := fun _ => Space (n + 1) → ℝ) f g)) := by
  set θ₁ := CW.θ
  set θ₂ := W'.θ
  have h₁ : R n θ₁ := CW.hθ
  have h₂ : R n θ₂ := W'.hθ
  have hsub : S ∩ region θ₁ θ₂ κ ⊆ S := inter_subset_left
  -- assemble a common writing from writings of the old family and of the new function
  have assemble : ∀ (D : Set (Space (n + 1))) (θ : Space n → ℝ), R n θ →
      (V : ∀ i, Writing (R n) D (f i)) → (∀ i, (V i).θ = θ) →
      (V' : Writing (R n) D g) → V'.θ = θ →
        Nonempty (CommonWriting (R n) D (Fin.snoc (α := fun _ => Space (n + 1) → ℝ) f g)) := by
    intro D θ hθ V hV V' hV'
    classical
    refine ⟨⟨θ, hθ, fun i => if h : i = Fin.last m then
      V'.congr (fun z _ => by rw [h, Fin.snoc_last]) else
      (V (i.castPred h)).congr (fun z _ => by
        conv_rhs => rw [← Fin.castSucc_castPred i h]
        rw [Fin.snoc_castSucc]), fun i => ?_⟩⟩
    by_cases h : i = Fin.last m
    · simp only [h, dite_true]; exact hV'
    · simp only [h, dite_false]; exact hV _
  rcases κ with _ | _ | _ | ⟨s₀, s₁⟩ | ⟨s₀, s₁, s₃⟩ | ⟨s₀, s₃⟩
  · -- the graph of the first center
    have hg : ∀ z ∈ S ∩ region θ₁ θ₂ (Sum.inl ()), z (Fin.last n) = θ₁ (Fin.init z) :=
      fun z hz => hz.2
    exact assemble _ θ₁ h₁ (fun i => ((CW.W i).restrict hsub).collapse hB h₁ hg h₁)
      (fun i => rfl) ((W'.restrict hsub).collapse hB h₁ hg h₁) rfl
  · -- the graph of the second center
    have hg : ∀ z ∈ S ∩ region θ₁ θ₂ (Sum.inr (Sum.inl ())), z (Fin.last n) = θ₂ (Fin.init z) :=
      fun z hz => hz.2
    exact assemble _ θ₁ h₁ (fun i => ((CW.W i).restrict hsub).collapse hB h₂ hg h₁)
      (fun i => rfl) ((W'.restrict hsub).collapse hB h₂ hg h₁) rfl
  · -- equal centers
    have hF : DistFactor (R n) (S ∩ region θ₁ θ₂ (Sum.inr (Sum.inr (Sum.inl ()))))
        (fun z => dist₁ (W'.restrict hsub).θ z) θ₁ :=
      DistFactor.ofEq hB (fun z hz => by
        show |z (Fin.last n) - θ₂ (Fin.init z)| = |z (Fin.last n) - θ₁ (Fin.init z)|
        rw [hz.2.1])
    exact assemble _ θ₁ h₁ (fun i => (CW.W i).restrict hsub) (fun i => CW.hW i)
      ((W'.restrict hsub).recenter hB h₁ hF (fun z hz => hz.2.2)) rfl
  · -- near the first center
    obtain ⟨F, -⟩ := factor_near hB h₁ h₂ s₀ s₁
    have hF := (F.restrict (inter_subset_right (s := S))).congr (d' := fun z => dist₁ (W'.restrict hsub).θ z)
      (fun z _ => rfl)
    exact assemble _ θ₁ h₁ (fun i => (CW.W i).restrict hsub) (fun i => CW.hW i)
      ((W'.restrict hsub).recenter hB h₁ hF (fun z hz => (side_sign hz.2.1.2).2)) rfl
  · -- away from both centers
    obtain ⟨F, -⟩ := factor_far hB h₁ h₂ s₀ s₁ s₃
    have hF := (F.restrict (inter_subset_right (s := S))).congr (d' := fun z => dist₁ (W'.restrict hsub).θ z)
      (fun z _ => rfl)
    exact assemble _ θ₁ h₁ (fun i => (CW.W i).restrict hsub) (fun i => CW.hW i)
      ((W'.restrict hsub).recenter hB h₁ hF (fun z hz => (side_sign hz.2.1.1.1.2).2)) rfl
  · -- near the second center
    obtain ⟨F, -⟩ := factor_near₂ hB h₁ h₂ s₀ s₃
    have hF (i : Fin m) := (F.restrict (inter_subset_right (s := S))).congr
      (d' := fun z => dist₁ ((CW.W i).restrict hsub).θ z) (fun z _ => by
        show dist₁ θ₁ z = dist₁ (CW.W i).θ z
        rw [CW.hW i])
    exact assemble _ θ₂ h₂
      (fun i => ((CW.W i).restrict hsub).recenter hB h₂ (hF i) (fun z hz => (side_sign hz.2.1.2).2))
      (fun i => rfl) (W'.restrict hsub) rfl

/-- Finitely many reduced functions have writings with a common center on the
cylinders of one finite cover. -/
theorem exists_common_center : ∀ {m : ℕ} (f : Fin m → Space (n + 1) → ℝ),
    (∀ i, R (n + 1) (f i)) →
    ∃ (k : ℕ) (D : Fin k → Set (Space (n + 1))), (∀ j, RCyl (R n) (D j)) ∧
      (∀ z, ∃ j, z ∈ D j) ∧ ∀ j, Nonempty (CommonWriting (R n) (D j) f)
  | 0, f, _ => ⟨1, fun _ => univ, fun _ => rcyl_univ, fun _ => ⟨0, mem_univ _⟩,
      fun _ => ⟨⟨fun _ => 0, hB.const 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩
  | m + 1, f, hf => by
      obtain ⟨k, C, hC, hcov, hCW⟩ := exists_common_center (fun i => f i.castSucc)
        (fun i => hf _)
      obtain ⟨l, E, hE, hEcov, hEW⟩ := hf (Fin.last m)
      have hf' : f = Fin.snoc (α := fun _ => Space (n + 1) → ℝ) (fun i => f i.castSucc)
          (f (Fin.last m)) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hf']
      -- common refinement of the two covers
      classical
      let G : Fin k ⊕ Fin l → Set (Space (n + 1)) := Sum.elim C E
      let e := Fintype.equivFin (Fin k ⊕ Fin l)
      obtain ⟨r, F, hF, hFcov, hdec⟩ := exists_cover_deciding hB (fun j => G (e.symm j))
        (fun j => by rcases e.symm j with a | b; exacts [hC a, hE b])
      have hdec' (t : Fin r) (a : Fin k ⊕ Fin l) : F t ⊆ G a ∨ Disjoint (F t) (G a) := by
        simpa only [Equiv.symm_apply_apply] using hdec t (e a)
      refine cover_refine hB (Q := fun S => ∃ a b, S ⊆ C a ∧ S ⊆ E b)
        (Q' := fun S => Nonempty (CommonWriting (R n) S
          (Fin.snoc (α := fun _ => Space (n + 1) → ℝ) (fun i => f i.castSucc) (f (Fin.last m)))))
        (fun hTS ⟨W⟩ => ⟨W.restrict hTS⟩) hF hFcov (fun t => ?_) ?_
      · by_cases hne : (F t).Nonempty
        · obtain ⟨z, hz⟩ := hne
          obtain ⟨a, ha⟩ := hcov z
          obtain ⟨b, hb⟩ := hEcov z
          refine ⟨a, b, ?_, ?_⟩
          · rcases hdec' t (Sum.inl a) with h | h
            · exact h
            · exact absurd ha (disjoint_left.mp h hz)
          · rcases hdec' t (Sum.inr b) with h | h
            · exact h
            · exact absurd hb (disjoint_left.mp h hz)
        · rw [not_nonempty_iff_eq_empty] at hne
          exact ⟨(hcov 0).choose, (hEcov 0).choose, by rw [hne]; exact empty_subset _,
            by rw [hne]; exact empty_subset _⟩
      · rintro C' _ ⟨a, b, ha, hb⟩
        let CW := (hCW a).some.restrict ha
        let W' := ((hEW b).some).restrict hb
        let eκ := Fintype.equivFin RegionKind
        refine ⟨Fintype.card RegionKind, fun j => region CW.θ W'.θ (eκ.symm j),
          fun j => rset_region hB CW.hθ W'.hθ _, fun z => ?_, fun j => merge_region hB CW W' _⟩
        obtain ⟨κ, hκ⟩ := exists_region CW.θ W'.θ z
        exact ⟨eκ κ, by simpa using hκ⟩

end Merge

end Hilbert16.SetCells.Reduced
