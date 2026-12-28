import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The formal identity of the Taylor tree

Along `γ` every prefix carries exactly the tail monomial, and every other child
of an on-path prefix is strictly larger. Hence every nonzero leaf exponent is
at least `γ` lexicographically, and the leaf at `γ` has coefficient one: the
tree is `single γ` times a positive unit of constant term one.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

open Classical
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint TaylorSeries Filter

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The tail monomial of `γ` at depth `d`. -/
def mainTerm (γ : Space m) (d : ℕ) : TaylorTerm m d :=
  ⟨1, [], 0, fun l => if d ≤ l.val then γ l else 0⟩

theorem monomial_eq_mainTerm (γ : Space m) :
    (TaylorTerm.monomial γ : TaylorTerm m 0) = mainTerm γ 0 := by
  simp [TaylorTerm.monomial, mainTerm]

namespace BandExpansion

variable (F) {d : ℕ}

theorem backgroundIncrement_positive (K : BandChildren m d) (l : Fin m) :
    Positive (backgroundIncrement K l) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  have := (List.mem_filter.mp ha).2
  simpa using this

theorem rateDifference_positive (K : BandChildren m d) (M : ℝ) :
    ∀ l : Fin m, Positive (rateDifference F K M l) := by
  intro l
  induction hl : m - l.val using Nat.strong_induction_on generalizing l with
  | _ r ih =>
    rw [rateDifference]
    split_ifs with hfree
    · exact positive_nil
    · have hinner : Positive
          ((List.finRange m).attach.flatMap (fun q =>
            if _h : l < q.1 then
              TaylorSeries.smul (F.coefficient l q.1 : ℂ) (rateDifference F K M q.1)
            else []) ++ backgroundIncrement K l) := by
        refine positive_append (positive_flatMap _ _ fun q _ => ?_)
          (backgroundIncrement_positive K l)
        split_ifs with hq
        · exact positive_smul _ (ih (m - q.1.val) (by omega) q.1 rfl)
        · exact positive_nil
      have hZ : LowerBound 0 ([(0, dependentScale F l)] : TaylorSeries m (d + 1)) := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact le_rfl
      exact positive_truncate M (positive_mul_right hZ (positive_expSubOne M hinner))

theorem coeffAt_zero_backgroundFactor (K : BandChildren m d) (M : ℝ) (τ : TaylorTerm m d)
    (l : Fin m) : coeffAt 0 (backgroundFactor K M τ l) = [TaylorTerm.one] := by
  unfold backgroundFactor
  split_ifs
  · exact coeffAt_zero_one
  · exact coeffAt_zero_expTrunc M (positive_smul _ (backgroundIncrement_positive K l))

theorem coeffAt_zero_backgrounds (K : BandChildren m d) (M : ℝ) (hM : 0 < M)
    (τ : TaylorTerm m d) :
    ∀ ls : List (Fin m), coeffAt 0 (ls.foldr
      (fun l acc => TaylorSeries.mulTrunc M (backgroundFactor K M τ l) acc)
      TaylorSeries.one) = [TaylorTerm.one]
  | [] => coeffAt_zero_one
  | l :: ls => by
    rw [List.foldr_cons, coeffAt_zero_mulTrunc hM (backgroundFactor_lowerBound K M τ l)
      (backgrounds_lowerBound K M τ ls), coeffAt_zero_backgroundFactor K M τ l,
      coeffAt_zero_backgrounds K M hM τ ls]
    simp [TaylorTerm.one_mul]

theorem coeffAt_zero_shape {M' : ℝ} (hM' : 0 < M') (base : TaylorTerm m (d + 1))
    {B x : TaylorSeries m (d + 1)} (hB : LowerBound 0 B) (hB0 : coeffAt 0 B = [TaylorTerm.one])
    (hx : Positive x) :
    coeffAt 0 (TaylorSeries.mul [(0, base)]
      (TaylorSeries.mul TaylorSeries.one (TaylorSeries.mulTrunc M' B (TaylorSeries.expTrunc M' x)))) =
      [base] := by
  have hbase : LowerBound 0 ([(0, base)] : TaylorSeries m (d + 1)) := by
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact le_rfl
  have hR : LowerBound 0 (TaylorSeries.mulTrunc M' B (TaylorSeries.expTrunc M' x)) := by
    simpa using lowerBound_mulTrunc (M := M') hB (lowerBound_expTrunc hx.lowerBound)
  have hOR : LowerBound 0 (TaylorSeries.mul TaylorSeries.one
      (TaylorSeries.mulTrunc M' B (TaylorSeries.expTrunc M' x))) := by
    simpa using lowerBound_mul lowerBound_one hR
  rw [coeffAt_zero_mul hbase hOR, coeffAt_zero_mul lowerBound_one hR,
    coeffAt_zero_mulTrunc hM' hB (lowerBound_expTrunc hx.lowerBound), hB0,
    coeffAt_zero_expTrunc M' hx, coeffAt_zero_one]
  have hb0 : coeffAt 0 ([(0, base)] : TaylorSeries m (d + 1)) = [base] := by
    simp [coeffAt]
  rw [hb0]
  simp [TaylorTerm.mul_one]

theorem baseTerm_main (γ : Space m) : baseTerm (mainTerm γ d) = mainTerm γ (d + 1) := by
  simp only [baseTerm, mainTerm, TaylorTerm.mk.injEq, true_and]
  funext l
  show (if d < l.val then (if d ≤ l.val then γ l else 0) else 0) = _
  by_cases h1 : d < l.val
  · have h2 : d + 1 ≤ l.val := h1
    simp [h1, Nat.le_of_lt h1, h2]
  · have h2 : ¬ d + 1 ≤ l.val := by omega
    simp [h1, h2]

/-- The on-path expansion: the exponent `γ_d` carries exactly the next tail monomial. -/
theorem coeffAt_expandTerm_main (K : BandChildren m d) (hd : d < m) (γ : Space m) {M : ℝ}
    (hM : γ ⟨d, hd⟩ < M) :
    coeffAt (γ ⟨d, hd⟩) (expandTerm F K hd M (mainTerm γ d)) = [mainTerm γ (d + 1)] := by
  have he : (mainTerm γ d).rate ⟨d, hd⟩ = γ ⟨d, hd⟩ := by simp [mainTerm]
  have hfac : (mainTerm γ d).factors = [] := rfl
  have hmin : TaylorSeries.minExponent (TaylorSeries.one : TaylorSeries m (d + 1)) = 0 := by
    simp [TaylorSeries.minExponent, TaylorSeries.one]
  have hM' : 0 < M - γ ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent
      (TaylorSeries.one : TaylorSeries m (d + 1))) := by
    rw [hmin]
    simp only [min_self, sub_zero]
    linarith
  unfold expandTerm
  simp only [he, hfac, List.foldr_nil]
  rw [coeffAt_truncate hM, coeffAt_shift, sub_self]
  rw [coeffAt_zero_shape hM' _ (backgrounds_lowerBound K _ _ _)
    (coeffAt_zero_backgrounds K _ hM' _ _)
    (positive_flatMap _ _ fun l _ => by
      split_ifs
      · exact positive_smul _ (rateDifference_positive F K _ l)
      · exact positive_nil), baseTerm_main]

theorem childTerms_main {K : ℝ → BandChildren m d} {kidShift : TaylorTerm m d → ℝ} (hd : d < m)
    (γ : Space m) :
    childTerms F K kidShift hd (γ ⟨d, hd⟩) [mainTerm γ d] = [mainTerm γ (d + 1)] := by
  simp only [childTerms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact coeffAt_expandTerm_main F _ hd γ (lt_childCutoff _)

end BandExpansion

/-- Along `γ`, every prefix carries exactly the tail monomial. -/
theorem labelTerms_onPath (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    ∀ (d : ℕ) (hd : d ≤ m), labelTerms C γ sign d hd (prefixOf γ d hd) = [mainTerm γ d]
  | 0, _ => by
    change [TaylorTerm.monomial γ] = _
    rw [monomial_eq_mainTerm]
  | d + 1, hd => by
    rw [labelTerms_succ, prefixOf_init, labelTerms_onPath C γ sign d (Nat.le_of_succ_le hd),
      prefixOf_last]
    exact BandExpansion.childTerms_main F hd γ

/-- Children of an on-path prefix are at least the on-path exponent. -/
theorem onPath_child_ge (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    {c : ℝ} (hc : c ∈ taylorChildren C γ sign j (PacketLabel.takePrefix γ j)) : γ j ≤ c := by
  obtain ⟨τ, hτ, t, hct⟩ := exists_of_mem_taylorChildren hc
  have hterms : prefixTerms C γ sign j (PacketLabel.takePrefix γ j) = [mainTerm γ j.val] :=
    labelTerms_onPath C γ sign j.val j.isLt.le
  rw [hterms, List.mem_singleton] at hτ
  subst hτ
  have hlow := expandTerm_ge C sign j.val j.isLt _ _ (mainTerm γ j.val) (c, t) hct
  simpa [termLower, mainTerm] using hlow

/-- The leaf at `γ` has coefficient one. -/
theorem leafGerm_onPath (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    leafGerm C sign (leafTerms C γ sign γ) = 1 := by
  have h : leafTerms C γ sign γ = [mainTerm γ m] := labelTerms_onPath C γ sign m le_rfl
  rw [h]
  apply Subtype.ext
  change ((fun t : Space n => leafValue C sign [mainTerm γ m] (fun j => (t j : ℂ))) :
    Germ (𝓝 b) ℂ) = ((fun _ : Space n => (1 : ℂ)) : Germ (𝓝 b) ℂ)
  congr 1
  funext t
  simp [leafValue, leafTermValue, mainTerm]

/-- Lexicographic comparison from the first differing coordinate. -/
theorem exponentOfCoordinates_le_of_first {m : ℕ} (γ ν : Space m)
    (h : ∀ i : Fin m, (∀ j : Fin m, j < i → ν j = γ j) → γ i ≤ ν i) :
    exponentOfCoordinates m γ ≤ exponentOfCoordinates m ν := by
  induction m with
  | zero => exact le_of_eq rfl
  | succ m ih =>
    have h0 : γ 0 ≤ ν 0 := h 0 fun j hj => absurd hj (Fin.not_lt_zero j)
    rcases lt_or_eq_of_le h0 with hlt | heq
    · apply le_of_lt
      exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
    · have htail : exponentOfCoordinates m (Fin.tail γ) ≤ exponentOfCoordinates m (Fin.tail ν) := by
        refine ih (Fin.tail γ) (Fin.tail ν) fun i hi => ?_
        refine h i.succ fun j hj => ?_
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact heq.symm
        · exact hi j' (Fin.succ_lt_succ_iff.mp hj)
      rcases lt_or_eq_of_le htail with htl | hte
      · apply le_of_lt
        exact Prod.Lex.lt_iff.mpr (Or.inr ⟨heq, htl⟩)
      · apply le_of_eq
        change toLex (γ 0, exponentOfCoordinates m (Fin.tail γ)) =
          toLex (ν 0, exponentOfCoordinates m (Fin.tail ν))
        rw [heq, hte]

/-- Every admitted leaf is at least `γ`. -/
theorem admitted_ge (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (ν : Space m)
    (hν : AdmittedLeaf C γ sign ν) :
    exponentOfCoordinates m γ ≤ exponentOfCoordinates m ν := by
  refine exponentOfCoordinates_le_of_first γ ν fun i hi => ?_
  have hpre : PacketLabel.takePrefix ν i = PacketLabel.takePrefix γ i := by
    funext t
    exact hi ⟨t.val, lt_trans t.isLt i.isLt⟩ t.isLt
  have hc := hν i
  rw [hpre] at hc
  exact onPath_child_ge C γ sign i hc

end Hilbert16.ExponentialMonomial

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The Taylor tree divided by its leading monomial. -/
def taylorUnit (C : PacketCore Tag F n b) (γ : Space m) : PairedArray m n b := fun sign =>
  { coeff := fun ε => (taylorArray C γ sign).coeff (ε + exponentOfCoordinates m γ)
    prefixLeftFinite := by
      refine Retest.PrefixLeftFinite.mono
        ((Retest.PrefixLeftFinite.of_finite
          (Set.finite_singleton (-exponentOfCoordinates m γ))).add
            (taylorArray C γ sign).prefixLeftFinite) ?_
      intro ε hε
      exact ⟨-exponentOfCoordinates m γ, rfl, ε + exponentOfCoordinates m γ, hε, by abel_nf⟩ }

theorem taylorUnit_positive (C : PacketCore Tag F n b) (γ : Space m) :
    (taylorUnit C γ).IsPositive := by
  intro sign ε hε
  by_contra hne
  have hadm := admitted_of_leafGerm_ne_zero C γ sign _ hne
  have hge := admitted_ge C γ sign _ hadm
  rw [exponentOfCoordinates_coordinates] at hge
  have : (0 : Retest.FlagExponent m) ≤ ε := by
    have h := add_le_add_right hge (-exponentOfCoordinates m γ)
    simpa [add_assoc, add_comm, add_left_comm] using h
  exact absurd hε (not_lt_of_ge this)

theorem taylorUnit_constant (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    ((taylorUnit C γ) sign).coeff 0 = 1 := by
  change leafGerm C sign (leafTerms C γ sign
    (exponentCoordinates m (0 + exponentOfCoordinates m γ))) = 1
  rw [zero_add, exponentCoordinates_ofCoordinates]
  exact leafGerm_onPath C γ sign

/-- The Taylor tree is `single γ` times its unit.
Source: 04-calculus.tex:337–354. -/
theorem taylorTree_formal (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    ((taylorTree C γ).array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((taylorUnit C γ) sign).toHahnSeries := by
  ext ε
  rw [← sub_add_cancel ε (exponentOfCoordinates m γ), HahnSeries.coeff_single_mul_add, one_mul]
  rfl

#print axioms taylorUnit_positive
#print axioms taylorTree_formal

end Hilbert16.ExponentialMonomial
