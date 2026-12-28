import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
/-!
# A common lower bound of the additive rooms over a frame

The room data of the additive models of boxes fitting a frame range over
finitely many values once the bound ratio is fixed.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/- Proof sketch. As `exists_zero_room_lower` (SimpleZero/Skeleton.lean). The value
`κ (nonzeroRoomData N hlam σ (M / R))` depends on N only through
k := N.factor.ordinaryCount ≤ F.argumentCountBound, n := N.profiles.count ≤ F.profileCountBound,
the clock powers r j ∈ F.profilePowers.image Prod.fst and λ := N.clockPower ∈ F.clockPowers (λ ≠ 0),
and σ ∈ {-1, 1}. Index the finite type
I := Σ (k : Fin (argBound+1)) (n : Fin (PCB+1)), (Fin n → F.profilePowers.image Prod.fst) ×
  {l // l ∈ F.clockPowers ∧ l ≠ 0} × Bool, and define for each index the raw room data
⟨⟨n + 1, Fin.snoc (fun j => r j / l) (-1), _⟩, k, if b then 1 else -1, M / R⟩ (the nonzero proof:
r j ≠ 0 may fail for raw indices; restrict r to values ≠ 0 too, using
`box_profile_clockPower_ne`). Take δ := a positive lower bound of κ over the finite index
(`exists_pos_lower` in PowerNozero/Family.lean). For a given N choose the index of its data; the
room data agree (the `SlowProfileList` structure is equal by `cases`/congr on count and exponent). -/
/-- The additive rooms of the boxes fitting a frame have a common positive
lower bound. -/
theorem exists_nonzero_room_lower (F : TerminalAnalyticFrame)
    (κ : Elimination.AdditiveARoomData → ℝ) (hκ : ∀ D, 0 < κ D) (ρ : ℝ) :
    ∃ δ > 0, ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A) (ε : ℝ)
      (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0),
      N.profiles.FitsFrame F → N.factor.FitsFrame F → N.clockPower ∈ F.clockPowers →
      ∀ σ : ℝ, (σ = -1 ∨ σ = 1) → δ ≤ κ (nonzeroRoomData N hlam σ ρ) := by
  classical
  let Rate := {q : ℚ // q ∈ (F.profilePowers.image Prod.fst).filter (fun q => q ≠ 0)}
  let Clock := {l : ℚ // l ∈ F.clockPowers.filter (fun l => l ≠ 0)}
  let I := Σ (k : Fin (F.argumentCountBound + 1)) (n : Fin (F.profileCountBound + 1)),
    (Fin n → Rate) × Clock × Bool
  have hRateFinite : (((F.profilePowers.image Prod.fst).filter (fun q => q ≠ 0) : Finset ℚ) : Set ℚ).Finite :=
    Finset.finite_toSet _
  have hClockFinite : ((F.clockPowers.filter (fun l => l ≠ 0) : Finset ℚ) : Set ℚ).Finite :=
    Finset.finite_toSet _
  letI : Finite Rate := hRateFinite.to_subtype
  letI : Finite Clock := hClockFinite.to_subtype
  let rawSlow : ∀ (n : ℕ), (Fin n → Rate) → Clock → SlowProfileList := fun n r l =>
    { count := n + 1
      exponent := Fin.snoc (fun j => (r j).val / l.val) (-1)
      nonzero := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp
        · simp only [Fin.snoc_castSucc]
          exact div_ne_zero (Finset.mem_filter.mp (r i).property).2
            (Finset.mem_filter.mp l.property).2 }
  let rawData : ∀ (k n : ℕ), (Fin n → Rate) → Clock → Bool →
      Hilbert16.Blueprint.Elimination.AdditiveARoomData :=
    fun k n r l b => ⟨rawSlow n r l, k, if b then 1 else -1, ρ⟩
  let f : I → ℝ := fun i => κ (rawData i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  have hf : ∀ i, 0 < f i := fun i => hκ (rawData i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  haveI : Finite I := inferInstance
  have hbound : ∃ δ > 0, ∀ i, δ ≤ f i := by
    by_cases hI : Nonempty I
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
      exact ⟨f i₀, hf i₀, hi₀⟩
    · letI : IsEmpty I := ⟨fun i => hI ⟨i⟩⟩
      exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  obtain ⟨δ, hδ, hle⟩ := hbound
  refine ⟨δ, hδ, ?_⟩
  intro d a A P ε N hlam hprof hfactor hclock σ hσ
  have hn : N.profiles.count ≤ F.profileCountBound := hprof.1
  have hk : N.factor.ordinaryCount ≤ F.argumentCountBound := by
    have h := hfactor.1
    omega
  let r : Fin N.profiles.count → Rate := fun j =>
    ⟨N.profiles.clockPower j,
      Finset.mem_filter.mpr ⟨
        Finset.mem_image.mpr ⟨(N.profiles.clockPower j, N.profiles.statePower j), hprof.2 j, rfl⟩,
        box_profile_clockPower_ne N j⟩⟩
  let l : Clock := ⟨N.clockPower, Finset.mem_filter.mpr ⟨hclock, hlam⟩⟩
  rcases hσ with hσ | hσ
  · let i : I := ⟨⟨N.factor.ordinaryCount, Nat.lt_succ_of_le hk⟩,
      ⟨⟨N.profiles.count, Nat.lt_succ_of_le hn⟩, r, l, false⟩⟩
    have hslow : nonzeroSlow N hlam = rawSlow N.profiles.count r l := rfl
    have hdata : nonzeroRoomData N hlam σ ρ =
        rawData N.factor.ordinaryCount N.profiles.count r l false := by
      subst σ
      change nonzeroRoomData N hlam (-1) ρ =
        ⟨rawSlow N.profiles.count r l, N.factor.ordinaryCount, -1, ρ⟩
      rw [← hslow]
      rfl
    rw [hdata]
    exact hle i
  · let i : I := ⟨⟨N.factor.ordinaryCount, Nat.lt_succ_of_le hk⟩,
      ⟨⟨N.profiles.count, Nat.lt_succ_of_le hn⟩, r, l, true⟩⟩
    have hslow : nonzeroSlow N hlam = rawSlow N.profiles.count r l := rfl
    have hdata : nonzeroRoomData N hlam σ ρ =
        rawData N.factor.ordinaryCount N.profiles.count r l true := by
      subst σ
      change nonzeroRoomData N hlam 1 ρ =
        ⟨rawSlow N.profiles.count r l, N.factor.ordinaryCount, 1, ρ⟩
      rw [← hslow]
      rfl
    rw [hdata]
    exact hle i

end Hilbert16.BoxKernels
