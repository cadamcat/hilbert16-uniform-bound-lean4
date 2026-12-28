import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Definable predicates

A predicate on `Space n` is definable when the set where it holds is
globally subanalytic. Definable predicates are closed under the logical
connectives and under quantification over a last coordinate or a final
block of coordinates. Polynomial comparisons, membership of polynomial
substitutions in definable sets, and graphs of definable functions are
definable atoms.

The closure lemmas are stated so that a predicate written with ordinary
binders is decomposed by applying them in the order of its connectives.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

/-- A real function on coordinate space given by a polynomial. -/
def IsPoly {n : ℕ} (f : Space n → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, ∀ x, f x = MvPolynomial.eval x p

namespace IsPoly

theorem coord {n : ℕ} (i : Fin n) : IsPoly (fun x : Space n => x i) :=
  ⟨MvPolynomial.X i, fun x => by simp⟩

theorem const {n : ℕ} (c : ℝ) : IsPoly (fun _ : Space n => c) :=
  ⟨MvPolynomial.C c, fun x => by simp⟩

theorem add {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by simp [hp, hq]⟩

theorem mul {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by simp [hp, hq]⟩

theorem neg {n : ℕ} {f : Space n → ℝ} (hf : IsPoly f) : IsPoly (fun x => -f x) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨-p, fun x => by simp [hp]⟩

theorem sub {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun x => by simp [hp, hq]⟩

theorem pow {n : ℕ} {f : Space n → ℝ} (hf : IsPoly f) (k : ℕ) :
    IsPoly (fun x => f x ^ k) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ k, fun x => by simp [hp]⟩

theorem congr {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (h : ∀ x, f x = g x) :
    IsPoly g := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p, fun x => (h x).symm.trans (hp x)⟩

/-- Precomposition with a polynomial map keeps a function polynomial. -/
theorem comp {m n : ℕ} {f : Space m → ℝ} (hf : IsPoly f) {F : Fin m → Space n → ℝ}
    (hF : ∀ j, IsPoly (F j)) : IsPoly (fun x => f (fun j => F j x)) := by
  obtain ⟨p, hp⟩ := hf
  choose q hq using hF
  refine ⟨MvPolynomial.bind₁ q p, fun x => ?_⟩
  show f (fun j => F j x) = _
  have h1 : (fun j => F j x) = fun j => MvPolynomial.eval x (q j) := funext fun j => hq j x
  rw [hp, h1]
  exact (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x q p).symm

end IsPoly

/-- A predicate whose truth set is globally subanalytic. -/
def Def {n : ℕ} (P : Space n → Prop) : Prop :=
  GloballySubanalytic {x | P x}

namespace Def

theorem of_set {n : ℕ} {S : Set (Space n)} (hS : GloballySubanalytic S) :
    Def (fun x => x ∈ S) := hS

theorem set {n : ℕ} {P : Space n → Prop} (h : Def P) : GloballySubanalytic {x | P x} := h

theorem congr {n : ℕ} {P Q : Space n → Prop} (h : Def P) (hPQ : ∀ x, P x ↔ Q x) :
    Def Q := by
  have hset : {x | P x} = {x | Q x} := Set.ext hPQ
  unfold Def
  rw [← hset]
  exact h

theorem _root_.Hilbert16.Preparation.GloballySubanalytic.congr' {n : ℕ} {S : Set (Space n)}
    {P : Space n → Prop} (hS : GloballySubanalytic S) (h : S = {x | P x}) : Def P := by
  unfold Def
  rw [← h]
  exact hS

theorem true' {n : ℕ} : Def (fun _ : Space n => True) := by
  unfold Def
  simpa only [ofPred_true] using (GloballySubanalytic.univ : GloballySubanalytic (univ : Set (Space n)))

theorem false' {n : ℕ} : Def (fun _ : Space n => False) := by
  unfold Def
  simpa only [ofPred_false] using (GloballySubanalytic.empty : GloballySubanalytic (∅ : Set (Space n)))

theorem not {n : ℕ} {P : Space n → Prop} (h : Def P) : Def (fun x => ¬ P x) :=
  GloballySubanalytic.compl h

theorem and {n : ℕ} {P Q : Space n → Prop} (hP : Def P) (hQ : Def Q) :
    Def (fun x => P x ∧ Q x) :=
  GloballySubanalytic.inter hP hQ

theorem or {n : ℕ} {P Q : Space n → Prop} (hP : Def P) (hQ : Def Q) :
    Def (fun x => P x ∨ Q x) :=
  GloballySubanalytic.union hP hQ

theorem imp {n : ℕ} {P Q : Space n → Prop} (hP : Def P) (hQ : Def Q) :
    Def (fun x => P x → Q x) :=
  (hP.not.or hQ).congr (fun x => by tauto)

theorem iff {n : ℕ} {P Q : Space n → Prop} (hP : Def P) (hQ : Def Q) :
    Def (fun x => P x ↔ Q x) :=
  ((hP.imp hQ).and (hQ.imp hP)).congr (fun x => by tauto)

/-- Existential quantification over one more real variable. -/
theorem exists' {n : ℕ} {P : Space n → ℝ → Prop}
    (h : Def (fun z : Space (n + 1) => P (Fin.init z) (z (Fin.last n)))) :
    Def (fun x => ∃ t, P x t) := by
  have hproj := GloballySubanalytic.projection h
  refine (Def.congr hproj ?_)
  intro x
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]

/-- Universal quantification over one more real variable. -/
theorem forall' {n : ℕ} {P : Space n → ℝ → Prop}
    (h : Def (fun z : Space (n + 1) => P (Fin.init z) (z (Fin.last n)))) :
    Def (fun x => ∀ t, P x t) :=
  ((exists' (P := fun x t => ¬ P x t) h.not).not).congr (fun x => by
    simp only [not_exists, not_not])

/-- The first block of a point of `Space (n + k)`. -/
def leftBlock {n k : ℕ} (z : Space (n + k)) : Space n := fun i => z (Fin.castAdd k i)

/-- The last block of a point of `Space (n + k)`. -/
def rightBlock {n k : ℕ} (z : Space (n + k)) : Space k := fun j => z (Fin.natAdd n j)

@[simp] theorem leftBlock_append {n k : ℕ} (x : Space n) (y : Space k) :
    leftBlock (Fin.append x y) = x := by
  funext i
  simp [leftBlock]

@[simp] theorem rightBlock_append {n k : ℕ} (x : Space n) (y : Space k) :
    rightBlock (Fin.append x y) = y := by
  funext j
  simp [rightBlock]

/-- Existential quantification over a block of real variables. -/
theorem existsBlock {n k : ℕ} {P : Space n → Space k → Prop}
    (h : Def (fun z : Space (n + k) => P (leftBlock z) (rightBlock z))) :
    Def (fun x => ∃ y : Space k, P x y) := by
  have hblock := GloballySubanalytic.exists_block (m := k) h
  refine Def.congr hblock ?_
  intro x
  simp only [mem_ofPred_eq, leftBlock_append, rightBlock_append]

/-- Universal quantification over a block of real variables. -/
theorem forallBlock {n k : ℕ} {P : Space n → Space k → Prop}
    (h : Def (fun z : Space (n + k) => P (leftBlock z) (rightBlock z))) :
    Def (fun x => ∀ y : Space k, P x y) :=
  ((existsBlock (P := fun x y => ¬ P x y) h.not).not).congr (fun x => by
    simp only [not_exists, not_not])

/-- A strict polynomial comparison is definable. -/
theorem lt {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    Def (fun x => f x < g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine Def.congr (GloballySubanalytic.polynomial_lt p q) ?_
  intro x
  simp only [hp, hq]

theorem le {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    Def (fun x => f x ≤ g x) :=
  (lt hg hf).not.congr (fun x => not_lt)

theorem eq {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    Def (fun x => f x = g x) :=
  ((le hf hg).and (le hg hf)).congr (fun x => ⟨fun h => le_antisymm h.1 h.2,
    fun h => ⟨h.le, h.ge⟩⟩)

theorem ne {n : ℕ} {f g : Space n → ℝ} (hf : IsPoly f) (hg : IsPoly g) :
    Def (fun x => f x ≠ g x) :=
  (eq hf hg).not

/-- Membership of a polynomial substitution in a definable set is definable. -/
theorem mem {n m : ℕ} {S : Set (Space m)} (hS : GloballySubanalytic S)
    {F : Fin m → Space n → ℝ} (hF : ∀ j, IsPoly (F j)) :
    Def (fun x => (fun j => F j x) ∈ S) := by
  choose p hp using hF
  refine Def.congr (hS.polynomialPreimage p) ?_
  intro x
  have hfun : (fun j => MvPolynomial.eval x (p j)) = (fun j => F j x) := by
    funext j
    exact (hp j x).symm
  simp only [mem_ofPred_eq, hfun]

/-- Membership of the initial block in a definable set is definable. -/
theorem mem_init {n : ℕ} {S : Set (Space n)} (hS : GloballySubanalytic S) :
    Def (fun z : Space (n + 1) => Fin.init z ∈ S) :=
  mem hS (F := fun j z => z (Fin.castSucc j)) (fun j => IsPoly.coord _)

/-- The graph relation of a definable function on a definable domain is definable. -/
theorem graph {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) :
    Def (fun z : Space (n + 1) => Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)) :=
  hf

/-- A definable function on a definable domain may be substituted at a
polynomial point inside a definable predicate. -/
theorem comp_fun {n m : ℕ} {B : Set (Space m)} {f : Space m → ℝ}
    (hf : GloballySubanalyticOn B f) {F : Fin m → Space n → ℝ} (hF : ∀ j, IsPoly (F j))
    {P : Space n → ℝ → Prop}
    (hP : Def (fun z : Space (n + 1) => P (Fin.init z) (z (Fin.last n)))) :
    Def (fun x => (fun j => F j x) ∈ B ∧ P x (f (fun j => F j x))) := by
  have hG : Def (fun z : Space (n + 1) =>
      (fun j => (fun j : Fin (m + 1) =>
        (Fin.snoc (fun j => F j (Fin.init z)) (z (Fin.last n)) : Space (m + 1)) j) j) ∈
        {w : Space (m + 1) | Fin.init w ∈ B ∧ w (Fin.last m) = f (Fin.init w)}) := by
    refine mem hf (F := fun j z => (Fin.snoc (fun j => F j (Fin.init z)) (z (Fin.last n)) :
      Space (m + 1)) j) ?_
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using IsPoly.coord (Fin.last n)
    · simp only [Fin.snoc_castSucc]
      obtain ⟨p, hp⟩ := hF i
      refine ⟨MvPolynomial.rename Fin.castSucc p, fun z => ?_⟩
      rw [MvPolynomial.eval_rename]
      exact hp (Fin.init z)
  have h := exists' (P := fun x t => ((fun j => F j x) ∈ B ∧ t = f (fun j => F j x)) ∧ P x t)
    (by
      refine (hG.and hP).congr ?_
      intro z
      simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last])
  refine h.congr ?_
  intro x
  constructor
  · rintro ⟨t, ⟨hB, rfl⟩, hP⟩
    exact ⟨hB, hP⟩
  · rintro ⟨hB, hP⟩
    exact ⟨_, ⟨hB, rfl⟩, hP⟩

/-- Membership of a point with polynomial coordinates and one more
polynomial last coordinate in a definable set is definable. -/
theorem mem_snoc {n m : ℕ} {S : Set (Space (m + 1))} (hS : GloballySubanalytic S)
    {F : Fin m → Space n → ℝ} (hF : ∀ j, IsPoly (F j)) {g : Space n → ℝ} (hg : IsPoly g) :
    Def (fun x => (Fin.snoc (fun j => F j x) (g x) : Space (m + 1)) ∈ S) := by
  refine (mem hS (F := fun j x => (Fin.snoc (fun j => F j x) (g x) : Space (m + 1)) j) ?_).congr
    (fun x => Iff.rfl)
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hF i

/-- A finite conjunction of definable predicates is definable. -/
theorem forall_fin {n K : ℕ} {Q : Fin K → Space n → Prop} (hQ : ∀ l, Def (Q l)) :
    Def (fun x => ∀ l, Q l x) := by
  refine (GloballySubanalytic.iInter (S := fun l => {x | Q l x}) hQ).congr' ?_
  ext x
  simp only [mem_iInter, mem_ofPred_eq]

/-- A finite disjunction of definable predicates is definable. -/
theorem exists_fin {n K : ℕ} {Q : Fin K → Space n → Prop} (hQ : ∀ l, Def (Q l)) :
    Def (fun x => ∃ l, Q l x) := by
  refine (GloballySubanalytic.iUnion (S := fun l => {x | Q l x}) hQ).congr' ?_
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]

end Def

/-- A definable function on the whole space, compared with a last coordinate. -/
theorem Def.fun_lt_last {n : ℕ} {f : Space n → ℝ} (hf : GloballySubanalyticOn univ f) :
    Def (fun z : Space (n + 1) => f (Fin.init z) < z (Fin.last n)) := by
  have h := Def.exists' (P := fun (z : Space (n + 1)) (a : ℝ) =>
      (Fin.snoc (Fin.init z) a : Space (n + 1)) ∈
        {w : Space (n + 1) | Fin.init w ∈ univ ∧ w (Fin.last n) = f (Fin.init w)} ∧
      a < z (Fin.last n)) (by
    refine Def.and ?_ ?_
    · exact Def.mem_snoc hf (F := fun j w => w (Fin.castSucc (Fin.castSucc j)))
        (fun j => IsPoly.coord _) (IsPoly.coord _)
    · exact Def.lt (IsPoly.coord _) (IsPoly.coord _))
  refine h.congr ?_
  intro z
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ha
  · intro hz
    exact ⟨_, rfl, hz⟩

/-- A last coordinate compared with a definable function on the whole space. -/
theorem Def.last_lt_fun {n : ℕ} {f : Space n → ℝ} (hf : GloballySubanalyticOn univ f) :
    Def (fun z : Space (n + 1) => z (Fin.last n) < f (Fin.init z)) := by
  have h := Def.exists' (P := fun (z : Space (n + 1)) (a : ℝ) =>
      (Fin.snoc (Fin.init z) a : Space (n + 1)) ∈
        {w : Space (n + 1) | Fin.init w ∈ univ ∧ w (Fin.last n) = f (Fin.init w)} ∧
      z (Fin.last n) < a) (by
    refine Def.and ?_ ?_
    · exact Def.mem_snoc hf (F := fun j w => w (Fin.castSucc (Fin.castSucc j)))
        (fun j => IsPoly.coord _) (IsPoly.coord _)
    · exact Def.lt (IsPoly.coord _) (IsPoly.coord _))
  refine h.congr ?_
  intro z
  simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ha
  · intro hz
    exact ⟨_, rfl, hz⟩

/-- A last coordinate equal to a definable function on the whole space. -/
theorem Def.last_eq_fun {n : ℕ} {f : Space n → ℝ} (hf : GloballySubanalyticOn univ f) :
    Def (fun z : Space (n + 1) => z (Fin.last n) = f (Fin.init z)) :=
  (Def.graph hf).congr (fun z => by simp only [mem_univ, true_and])

/-- Polynomial expressions in coordinates. -/
syntax "is_poly" : tactic
macro_rules
  | `(tactic| is_poly) => `(tactic| first
      | exact IsPoly.coord _
      | exact IsPoly.const _
      | (refine IsPoly.add ?_ ?_ <;> is_poly)
      | (refine IsPoly.sub ?_ ?_ <;> is_poly)
      | (refine IsPoly.mul ?_ ?_ <;> is_poly)
      | (refine IsPoly.neg ?_ <;> is_poly)
      | (refine IsPoly.pow ?_ _ <;> is_poly))

end Hilbert16.SetCells.OMinimal
