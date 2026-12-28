import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
/-!
# Actual raw functions of Taylor terms

A finite list of Taylor terms at band `d` is realized at one common
determination: the current band logarithms and backgrounds, and one
representative of every background-atlas raw that occurs as a factor, all
with the same lift. The value is the finite sum of the terms
`c · ∏ factors · exp (∑ p_l b_l) · exp (-∑_{l ≥ d} μ_l exp (L_l))`.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- All background-atlas factors occurring in a list of terms. -/
def termFactors {d : ℕ} (terms : List (TaylorTerm m d)) : Finset (Fin m × Space d) :=
  (terms.flatMap TaylorTerm.factors).toFinset

theorem mem_termFactors {d : ℕ} {terms : List (TaylorTerm m d)} {τ : TaylorTerm m d}
    (hτ : τ ∈ terms) {f : Fin m × Space d} (hf : f ∈ τ.factors) : f ∈ termFactors terms := by
  unfold termFactors
  rw [List.mem_toFinset, List.mem_flatMap]
  exact ⟨τ, hτ, hf⟩

/-- One common determination for a list of band-`band` terms. -/
structure TaylorRoom (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) where
  room : CurrentRoom C sign band
  factor : ∀ f : termFactors terms,
    ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).Representative
  factor_lift : ∀ f, ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).tag
    (factor f) = room.lift

namespace TaylorRoom

variable {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
  {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)

def domain : Set (ComplexSpace (n + k)) :=
  R.room.domain ∩ ⋂ f : termFactors terms,
    ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain (R.factor f)

theorem mem_domain (x : ComplexSpace (n + k)) :
    x ∈ R.domain ↔ x ∈ R.room.domain ∧ ∀ f : termFactors terms,
      x ∈ ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain (R.factor f) := by
  simp only [domain, Set.mem_inter_iff, Set.mem_iInter]

theorem domain_open : IsOpen R.domain :=
  R.room.domain_open.inter (isOpen_iInter_of_finite fun f =>
    ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).domain_open _)

/-- The value of one factor occurring in a listed term. -/
def factorValue (x : ComplexSpace (n + k)) (f : termFactors terms) : ℂ :=
  ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).value (R.factor f) x

/-- The value of one listed term. -/
def termValue (x : ComplexSpace (n + k)) (τ : TaylorTerm m band.val) (hτ : τ ∈ terms) : ℂ :=
  τ.coeff *
    (τ.factors.attach.map fun f => R.factorValue x ⟨f.1, mem_termFactors hτ f.2⟩).prod *
    Complex.exp (∑ l, (τ.background l : ℂ) *
      (C.background sign band l).value (R.room.background l) x) *
    Complex.exp (-∑ l ∈ Finset.univ.filter (band ≤ ·), (τ.rate l : ℂ) *
      Complex.exp ((C.logarithm sign band l).value (R.room.logarithm l) x))

/-- The finite sum of the listed terms. -/
def value (x : ComplexSpace (n + k)) : ℂ :=
  (terms.attach.map fun τ => R.termValue x τ.1 τ.2).sum

theorem factorValue_smooth (f : termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R.factorValue x f) R.domain :=
  (((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).smooth (R.factor f)).mono
    fun x hx => ((R.mem_domain x).mp hx).2 f

theorem termValue_smooth (τ : TaylorTerm m band.val) (hτ : τ ∈ terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => R.termValue x τ hτ) R.domain := by
  have hroom : R.domain ⊆ R.room.domain := fun x hx => ((R.mem_domain x).mp hx).1
  have hprod : ∀ L : List {f // f ∈ τ.factors},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map fun f =>
        R.factorValue x ⟨f.1, mem_termFactors hτ f.2⟩).prod) R.domain := by
    intro L
    induction L with
    | nil => simpa using contDiffOn_const
    | cons f L ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (R.factorValue_smooth ⟨f.1, mem_termFactors hτ f.2⟩).mul ih
  have hbg : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Complex.exp (∑ l, (τ.background l : ℂ) *
      (C.background sign band l).value (R.room.background l) x)) R.domain := by
    refine ContDiffOn.cexp (ContDiffOn.sum fun l _ => contDiffOn_const.mul ?_)
    exact ((C.background sign band l).smooth (R.room.background l)).mono
      fun x hx => ((R.room.mem_domain x).mp (hroom hx)).2 l
  have hrate : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Complex.exp (-∑ l ∈ Finset.univ.filter (band ≤ ·),
      (τ.rate l : ℂ) * Complex.exp ((C.logarithm sign band l).value
        (R.room.logarithm l) x))) R.domain := by
    refine ContDiffOn.cexp (ContDiffOn.neg (ContDiffOn.sum fun l _ =>
      contDiffOn_const.mul (ContDiffOn.cexp ?_)))
    exact ((C.logarithm sign band l).smooth (R.room.logarithm l)).mono
      fun x hx => ((R.room.mem_domain x).mp (hroom hx)).1 l
  exact ((contDiffOn_const.mul (hprod _)).mul hbg).mul hrate

theorem smooth : ContDiffOn ℝ (⊤ : ℕ∞) R.value R.domain := by
  have h : ∀ L : List {τ // τ ∈ terms},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map fun τ => R.termValue x τ.1 τ.2).sum) R.domain := by
    intro L
    induction L with
    | nil => simpa using contDiffOn_const
    | cons τ L ih =>
      simpa only [List.map_cons, List.sum_cons] using (R.termValue_smooth τ.1 τ.2).add ih
  exact h _

theorem overlap (S : TaylorRoom C sign band terms) (htag : R.room.lift = S.room.lift) :
    Set.EqOn R.value S.value (R.domain ∩ S.domain) := by
  intro x hx
  have hR := (R.mem_domain x).mp hx.1
  have hS := (S.mem_domain x).mp hx.2
  have hfac : ∀ f : termFactors terms, R.factorValue x f = S.factorValue x f := fun f =>
    ((C.backgroundAtlas f.1.1).raw sign ⟨band.castSucc, f.1.2⟩).overlap (R.factor f) (S.factor f)
      ((R.factor_lift f).trans (htag.trans (S.factor_lift f).symm)) ⟨hR.2 f, hS.2 f⟩
  have hbg : ∀ l, (C.background sign band l).value (R.room.background l) x =
      (C.background sign band l).value (S.room.background l) x := fun l =>
    (C.background sign band l).overlap _ _
      ((R.room.background_lift l).trans (htag.trans (S.room.background_lift l).symm))
      ⟨((R.room.mem_domain x).mp hR.1).2 l, ((S.room.mem_domain x).mp hS.1).2 l⟩
  have hlog : ∀ l, (C.logarithm sign band l).value (R.room.logarithm l) x =
      (C.logarithm sign band l).value (S.room.logarithm l) x := fun l =>
    (C.logarithm sign band l).overlap _ _
      ((R.room.logarithm_lift l).trans (htag.trans (S.room.logarithm_lift l).symm))
      ⟨((R.room.mem_domain x).mp hR.1).1 l, ((S.room.mem_domain x).mp hS.1).1 l⟩
  unfold value termValue
  simp only [hfac, hbg, hlog]

end TaylorRoom

/-- The actual raw function of a list of band-`band` Taylor terms. -/
def taylorLifted (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (terms : List (TaylorTerm m band.val)) : LiftedFunction Tag (n + k) where
  Representative := TaylorRoom C sign band terms
  tag := fun R => R.room.lift
  domain := TaylorRoom.domain
  domain_open := TaylorRoom.domain_open
  value := TaylorRoom.value
  smooth := TaylorRoom.smooth
  overlap := fun R S h => R.overlap S h

/-- The empty list of terms is the zero function. -/
theorem taylorLifted_nil_value (C : PacketCore Tag F n b) (sign : Bool) (band : Fin m)
    (R : (taylorLifted C sign band []).Representative) (x : ComplexSpace (n + k)) :
    (taylorLifted C sign band []).value R x = 0 := rfl

#print axioms taylorLifted

end Hilbert16.ExponentialMonomial
