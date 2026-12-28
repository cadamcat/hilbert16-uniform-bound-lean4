import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
/-!
# Children of the Taylor tree of an exponential monomial

At a prefix, the children are the exponents whose next-band Taylor terms do
not vanish formally. They are finite below every ceiling, since every exponent
is bounded below by the children of the background atlases independently of
the cutoff, and the cutoff only depends on the integer part of the exponent.
Source: 04-calculus.tex:245–277,337–346.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem atlasChildLower_le (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m)
    (l : Fin m) (α : Space d) {c : ℝ}
    (hc : c ∈ (C.backgroundAtlas l).tree.children sign ⟨d, hd⟩ α) :
    atlasChildLower C sign d hd l α ≤ c := by
  unfold atlasChildLower
  rw [Finset.fold_min_le]
  by_cases h0 : c ≤ 0
  · exact Or.inr ⟨c, (Set.Finite.mem_toFinset _).mpr ⟨hc, h0⟩, le_rfl⟩
  · exact Or.inl (le_of_lt (lt_of_not_ge h0))

theorem coreChildren_bound (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m)
    (M : ℝ) (l : Fin m) (α : Space d) :
    ∀ c ∈ (coreChildren C sign d hd M).kids l α, atlasChildLower C sign d hd l α ≤ c := by
  intro c hc
  have hc' := (Finset.mem_filter.mp hc).1
  exact atlasChildLower_le C sign d hd l α ((Set.Finite.mem_toFinset _).mp hc').1

theorem expandTerm_ge (C : PacketCore Tag F n b) (sign : Bool) (d : ℕ) (hd : d < m)
    (M M' : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.LowerBound (termLower C sign d hd τ)
      (BandExpansion.expandTerm F (coreChildren C sign d hd M') hd M τ) :=
  BandExpansion.expandTerm_lowerBound F _ hd M τ _ (coreChildren_bound C sign d hd M')

/-- The terms at a prefix of length `j`. -/
abbrev prefixTerms (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) : List (TaylorTerm m j.val) :=
  labelTerms C γ sign j.val j.isLt.le α

/-- The next-band terms at child exponent `c` of a prefix. -/
abbrev childTermsAt (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (c : ℝ) : List (TaylorTerm m (j.val + 1)) :=
  BandExpansion.childTerms F (fun M => coreChildren C sign j.val j.isLt M)
    (coreKidShift C sign j.val j.isLt) j.isLt c (prefixTerms C γ sign j α)

/-- Exponents with a formally nonvanishing next-band coefficient. -/
def taylorChildren (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) : Set ℝ :=
  {c | childTermsAt C γ sign j α c ≠ []}

theorem exists_of_mem_taylorChildren {C : PacketCore Tag F n b} {γ : Space m} {sign : Bool}
    {j : Fin m} {α : Space j.val} {c : ℝ} (hc : c ∈ taylorChildren C γ sign j α) :
    ∃ τ ∈ prefixTerms C γ sign j α, ∃ t, (c, t) ∈ BandExpansion.expandTerm F
      (coreChildren C sign j.val j.isLt
        (BandExpansion.childCutoff c + coreKidShift C sign j.val j.isLt τ)) j.isLt
      (BandExpansion.childCutoff c) τ := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hc
  obtain ⟨τ, hτ, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨e, t'⟩, hp, rfl⟩ := List.mem_map.mp ht
  have hp' := List.mem_filter.mp hp
  have hpc : e = c := by simpa using hp'.2
  subst hpc
  exact ⟨τ, hτ, t', hp'.1⟩

/-- Children are finite below every ceiling. -/
theorem taylorChildren_left_finite (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    (taylorChildren C γ sign j α ∩ Set.Iic M).Finite := by
  set terms := prefixTerms C γ sign j α
  set L : ℝ := (terms.map fun τ => termLower C sign j.val j.isLt τ).foldr min 0 with hLdef
  have hL : ∀ τ ∈ terms, L ≤ termLower C sign j.val j.isLt τ := by
    intro τ hτ
    have key : ∀ l : List (TaylorTerm m j.val), τ ∈ l →
        (l.map fun τ => termLower C sign j.val j.isLt τ).foldr min 0 ≤
          termLower C sign j.val j.isLt τ := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons σ l ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hl)
    exact key terms hτ
  let S : Set ℝ := ⋃ N ∈ (Finset.Icc ⌈L⌉ ⌈M⌉ : Finset ℤ), ⋃ τ ∈ terms.toFinset,
    ((BandExpansion.expandTerm F (coreChildren C sign j.val j.isLt
      ((N : ℝ) + 1 + coreKidShift C sign j.val j.isLt τ)) j.isLt
      ((N : ℝ) + 1) τ).map Prod.fst).toFinset
  have hS : S.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun N _ =>
      Set.Finite.biUnion (Finset.finite_toSet _) fun τ _ => Finset.finite_toSet _
  refine hS.subset ?_
  rintro c ⟨hc, hcM⟩
  obtain ⟨τ, hτ, t, hct⟩ := exists_of_mem_taylorChildren hc
  have hlow : termLower C sign j.val j.isLt τ ≤ c :=
    expandTerm_ge C sign j.val j.isLt _ _ τ (c, t) hct
  have hLc : L ≤ c := (hL τ hτ).trans hlow
  refine Set.mem_iUnion₂.mpr ⟨⌈c⌉, Finset.mem_coe.mpr
    (Finset.mem_Icc.mpr ⟨Int.ceil_mono hLc, Int.ceil_mono hcM⟩), Set.mem_iUnion₂.mpr
      ⟨τ, Finset.mem_coe.mpr (List.mem_toFinset.mpr hτ), Finset.mem_coe.mpr
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(c, t), hct, rfl⟩))⟩⟩

/-- A prefix of the first `d` coordinates. -/
def prefixOf (ν : Space m) (d : ℕ) (hd : d ≤ m) : Space d :=
  fun i => ν ⟨i.val, lt_of_lt_of_le i.isLt hd⟩

theorem prefixOf_init (ν : Space m) (d : ℕ) (hd : d + 1 ≤ m) :
    Fin.init (prefixOf ν (d + 1) hd) = prefixOf ν d (Nat.le_of_succ_le hd) := rfl

theorem prefixOf_last (ν : Space m) (d : ℕ) (hd : d + 1 ≤ m) :
    prefixOf ν (d + 1) hd (Fin.last d) = ν ⟨d, hd⟩ := rfl

theorem prefixOf_full (ν : Space m) : prefixOf ν m le_rfl = ν := rfl

theorem prefixOf_takePrefix (ν : Space m) (j : Fin m) :
    prefixOf ν j.val j.isLt.le = PacketLabel.takePrefix ν j := rfl

theorem labelTerms_succ (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (d : ℕ)
    (hd : d + 1 ≤ m) (α : Space (d + 1)) :
    labelTerms C γ sign (d + 1) hd α =
      BandExpansion.childTerms F (fun M => coreChildren C sign d hd M) (coreKidShift C sign d hd)
        hd (α (Fin.last d)) (labelTerms C γ sign d (Nat.le_of_succ_le hd) (Fin.init α)) := rfl

theorem childTerms_nil {d : ℕ} (K : ℝ → BandChildren m d) (kidShift : TaylorTerm m d → ℝ)
    (hd : d < m) (c : ℝ) : BandExpansion.childTerms F K kidShift hd c [] = [] := rfl

/-- Once a prefix has no terms, neither has any longer prefix of the same point. -/
theorem labelTerms_prefix_nil (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (ν : Space m) (d : ℕ) (hd : d ≤ m) (h : labelTerms C γ sign d hd (prefixOf ν d hd) = []) :
    ∀ e (he : e ≤ m), d ≤ e → labelTerms C γ sign e he (prefixOf ν e he) = [] := by
  intro e he hde
  induction e with
  | zero =>
    have : d = 0 := by omega
    subst this
    exact h
  | succ e ih =>
    rcases Nat.eq_or_lt_of_le hde with rfl | hlt
    · exact h
    · rw [labelTerms_succ, prefixOf_init, ih (Nat.le_of_succ_le he) (by omega)]
      rfl

end Hilbert16.ExponentialMonomial
