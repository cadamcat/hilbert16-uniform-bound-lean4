import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Leading terms under insertion of zero exponent coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.FlagSequences

variable {m M n N : ℕ}

def raiseExponent (e : Fin m ↪o Fin M) (ν : Retest.FlagExponent m) : Retest.FlagExponent M :=
  exponentOfCoordinates M (extendScaleCoefficient e (exponentCoordinates m ν))

/-- The first coordinate at which two old exponents disagree remains
the first one after extension. Source: `02-flags.tex:73–80`,
`04-calculus.tex:1107–1117`. -/
theorem raiseExponent_strictMono (e : Fin m ↪o Fin M) : StrictMono (raiseExponent e) := by
  classical
  intro μ ν lt
  let u := exponentCoordinates m μ
  let v := exponentCoordinates m ν
  let I := Finset.univ.filter fun i => u i ≠ v i
  have ne : I.Nonempty := by
    by_contra h
    have eq : u = v := by
      funext i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have := congrArg (exponentOfCoordinates m) eq
    simp only [u, v, exponentOfCoordinates_coordinates] at this
    exact lt.ne this
  let j := I.min' ne
  have prev (i : Fin m) (hi : i < j) : u i = v i := by
    by_contra h
    exact (not_le_of_gt hi) (Finset.min'_le I i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hj : u j < v j := by
    have diff : u j ≠ v j := (Finset.mem_filter.mp (I.min'_mem ne)).2
    rcases lt_or_gt_of_ne diff with h | h
    · exact h
    · have rev := exponentOfCoordinates_lt_of_first_difference v u j
        (fun i hi => (prev i hi).symm) h
      simp only [u, v, exponentOfCoordinates_coordinates] at rev
      exact (lt_asymm lt rev).elim
  apply exponentOfCoordinates_lt_of_first_difference _ _ (e j)
  · intro l hl
    by_cases inRange : l ∈ Set.range e
    · obtain ⟨i, rfl⟩ := inRange
      rw [extendScaleCoefficient_old, extendScaleCoefficient_old]
      exact prev i (e.lt_iff_lt.mp hl)
    · rw [extendScaleCoefficient_new e _ _ inRange, extendScaleCoefficient_new e _ _ inRange]
  · rw [extendScaleCoefficient_old, extendScaleCoefficient_old]
    exact hj

theorem raiseExponent_of_supported (e : Fin m ↪o Fin M) (ν : Retest.FlagExponent M)
    (supported : ∀ j, j ∉ range e → exponentCoordinates M ν j = 0) :
    ∃ μ, raiseExponent e μ = ν := by
  refine ⟨exponentOfCoordinates m (exponentCoordinates M ν ∘ e), ?_⟩
  unfold raiseExponent
  rw [exponentCoordinates_ofCoordinates]
  have eq : extendScaleCoefficient e (exponentCoordinates M ν ∘ e) = exponentCoordinates M ν := by
    funext j
    by_cases h : j ∈ range e
    · obtain ⟨i, rfl⟩ := h
      rw [extendScaleCoefficient_old]
      rfl
    · rw [extendScaleCoefficient_new e _ _ h, supported j h]
  rw [eq, exponentOfCoordinates_coordinates]

/-- Pullback by an ordinary coordinate selection reflects the zero
germ, since the unused variables can be fixed at their base values.
Source: `04-calculus.tex:1121–1133`. -/
theorem selector_germ_zero_iff (e : Fin n ↪ Fin N) {x : Space n} {y : Space N}
    (base : ∀ i, y (e i) = x i) (f : Germ (𝓝 x) ℂ) :
    ((Quotient.out f ∘ (coordinateSelector (𝕜 := ℝ) e)) : Germ (𝓝 y) ℂ) = 0 ↔ f = 0 := by
  classical
  let L := coordinateSelector (𝕜 := ℝ) e
  have hL : L y = x := funext base
  have hout : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 x) ℂ) = f := Quotient.out_eq f
  constructor
  · intro h
    let r : Space n → Space N := fun t j => if hj : ∃ i, e i = j then t hj.choose else y j
    have cont : Continuous r := by
      apply continuous_pi
      intro j
      dsimp only [r]
      split
      · exact continuous_apply _
      · exact continuous_const
    have rx : r x = y := by
      funext j
      dsimp only [r]
      split
      · rename_i h
        rw [← base, h.choose_spec]
      · rfl
    have right (t : Space n) : L (r t) = t := by
      funext i
      have hi : ∃ j, e j = e i := ⟨i, rfl⟩
      simp only [L, coordinateSelector_apply, r, dite_eq_left hi, e.injective hi.choose_spec]
    have limit : Tendsto r (𝓝 x) (𝓝 y) := rx ▸ cont.tendsto x
    have hz : (Quotient.out f ∘ L) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := Germ.coe_eq.mp h
    refine hout.symm.trans (Germ.coe_eq.mpr ?_)
    filter_upwards [limit.eventually hz] with t ht
    simpa only [Function.comp_apply, right] using ht
  · intro h
    have hz : Quotient.out f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := Germ.coe_eq.mp (hout.trans h)
    have limit : Tendsto L (𝓝 y) (𝓝 x) := hL ▸ L.continuous.tendsto y
    exact Germ.coe_eq.mpr (limit.eventually hz)

#print axioms raiseExponent_strictMono
#print axioms selector_germ_zero_iff

end Hilbert16.CleanRoom
