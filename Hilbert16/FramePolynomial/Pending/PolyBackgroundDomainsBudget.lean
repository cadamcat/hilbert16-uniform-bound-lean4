import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.PacketCalculus.Pending.PolyTransitionListsBudget
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- A source truncation keeps each of its children when the budget grows. -/
private theorem frameBackgroundPrefix_terms_budgetMono {T : PacketTree m n b}
    {sign : Bool} {j : Fin m} {α : Space j.val} {M M' : ℝ} (h : M ≤ M') {a : ℝ}
    (ha : a ∈ (sourcePrefixTruncation T sign j α M).terms) :
    a ∈ (sourcePrefixTruncation T sign j α M').terms := by
  have hc : (sourcePrefixTruncation T sign j α M).cutoff ≤
      (sourcePrefixTruncation T sign j α M').cutoff := by
    show max 0 M + 1 ≤ max 0 M' + 1
    have := max_le_max (le_refl (0 : ℝ)) h
    linarith
  obtain ⟨h1, h2⟩ := ((sourcePrefixTruncation T sign j α M).exact_terms a).mp ha
  exact ((sourcePrefixTruncation T sign j α M').exact_terms a).mpr
    ⟨h1, lt_of_lt_of_le h2 hc⟩

/-- Each background leaf of a transition remains a leaf at every larger budget. -/
private theorem frameBackgroundTransitionLeaves_budget (t : TransitionRequest m)
    (B : ℝ) (hB : t.budget ≤ B) (x : Fin m × Bool × Space m)
    (hx : x ∈ frameBackgroundTransitionLeaves C t) :
    x ∈ frameBackgroundTransitionLeaves C { t with budget := B } := by
  unfold frameBackgroundTransitionLeaves at hx ⊢
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨sign, hsign, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.mp hx
  refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
  refine List.mem_flatMap.mpr ⟨sign, hsign, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
  by_cases hlast : j.val + 1 = m
  · rw [dite_eq_left hlast] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨a,
      Finset.mem_toList.mpr
        (frameBackgroundPrefix_terms_budgetMono hB (Finset.mem_toList.mp ha)),
      rfl⟩
  · rw [dite_eq_right hlast] at hx
    cases hx

/-- Each background leaf of a transition or of a generated input transition
remains a leaf at every larger budget. -/
private theorem framePolyBackgroundTransitionLeaves_budget (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) (B : ℝ) (hB : t.budget ≤ B)
    (x : Fin m × Bool × Space m)
    (hx : x ∈ framePolyBackgroundTransitionLeaves A p t) :
    x ∈ framePolyBackgroundTransitionLeaves A p { t with budget := B } := by
  unfold framePolyBackgroundTransitionLeaves at hx ⊢
  obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx
  rcases List.mem_cons.mp hu with htu | hu
  · rw [htu] at hxu
    exact List.mem_flatMap.mpr ⟨{ t with budget := B }, List.mem_cons.mpr (Or.inl rfl),
      frameBackgroundTransitionLeaves_budget t B hB x hxu⟩
  · obtain ⟨N', hN, hmem⟩ :=
      polyTransitionSourceTransitions_budget_mono A p t B hB u hu
    exact List.mem_flatMap.mpr ⟨{ u with budget := N' }, List.mem_cons.mpr (Or.inr hmem),
      frameBackgroundTransitionLeaves_budget u N' hN x hxu⟩

/- Expand the domain and leaf flatMaps. The original transition moves directly
from t.budget to B; for a generated input transition use the public
polyTransitionSourceTransitions_budget_mono to keep sign, band and prefix
at a larger budget. sourcePrefixTruncation.exact_terms retains each old term
since max 0 M + 1 is monotone. The same leaf supplies both domain entries. -/
/-- Increasing a transition budget retains all of its background coefficient guards.
Source: 03-separation.tex:91–98; 04-calculus.tex:101–127,280–313. -/
theorem framePolyBackgroundTransitionDomains_budget (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) (B : ℝ)
    (U : Set (ComplexSpace n)) (hB : t.budget ≤ B)
    (hU : U ∈ framePolyBackgroundTransitionDomains A p t) :
    U ∈ framePolyBackgroundTransitionDomains A p { t with budget := B } := by
  unfold framePolyBackgroundTransitionDomains at hU ⊢
  obtain ⟨x, hx, hUx⟩ := List.mem_flatMap.mp hU
  exact List.mem_flatMap.mpr ⟨x,
    framePolyBackgroundTransitionLeaves_budget A p t B hB x hx, hUx⟩

end Hilbert16.FramePolynomial
