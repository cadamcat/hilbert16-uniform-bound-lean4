import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-!
# Flag scales at a test input are the scales of a chart determination
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

private theorem complexOrdinaryPart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem complexFreePart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexFreePart (T.input z) = fun l => Complex.exp (T.path.freeLog z l) := by
  funext l
  simp [complexFreePart, PacketTest.input]

private theorem flagScaleVector_eq_of_equations
    (F : FlagSignature m k) (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  classical
  let step := flagScaleStep F B X
  have hiterate : ∀ r (i : Fin m), m ≤ r + i.val → (step^[r] 0) i = Z i := by
    intro r
    induction r with
    | zero =>
        intro i hi
        omega
    | succ r ih =>
        intro i hi
        by_cases hfreei : i ∈ Set.range F.freeNode
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dite_eq_left hfreei]
          obtain ⟨l, hl⟩ := Set.mem_range.mp hfreei
          have hchoose : Classical.choose (Set.mem_range.mp hfreei) = l := by
            apply F.freeNode.injective
            calc
              F.freeNode (Classical.choose (Set.mem_range.mp hfreei)) = i :=
                Classical.choose_spec (Set.mem_range.mp hfreei)
              _ = F.freeNode l := hl.symm
          rw [hchoose, ← hl, hfree l]
        · rw [Function.iterate_succ_apply']
          simp only [step, flagScaleStep, dite_eq_right hfreei]
          have hsum : (∑ j, (F.coefficient i j : ℂ) * (step^[r] 0) j) =
              ∑ j, (F.coefficient i j : ℂ) * Z j := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient i j = 0
            · simp [hzero]
            · have hij : i < j := by
                by_contra hnot
                have hji : j ≤ i := le_of_not_gt hnot
                have htri := F.triangular i j hji
                exact hzero htri
              rw [ih j (by omega)]
          rw [hsum]
          exact (hdep i hfreei).symm
  unfold flagScaleVector
  funext i
  exact hiterate m i (by omega)

/- Proof sketch. Write `Z := fun l => (T.geometry.determination sign j).scale l z`, `hz' := T.geometry.domain_inside sign j hz`. `Z` is a fixed point of `flagScaleStep F (E.background (T.ordinary.value z)) (complexFreePart (T.input z))`: at a free node `F.freeNode l'`, `Z = exp (logarithm (freeNode l') z) = exp (T.path.freeLog z l')` (`free_identity`) `= (T.input z) (Fin.natAdd n l')` (`PacketTest.input`, `Fin.append_right`); at a dependent node, `dependency_identity` and `hbg` give `Z i = exp (∑ j, F.coefficient i j * Z j + E.background (T.ordinary.value z) i)`; `complexOrdinaryPart (T.input z) = T.ordinary.value z` (`Fin.append_left`). Triangularity (`F.triangular`: the step at node `i` only reads nodes `j > i`) gives by downward induction on `i` that the `r`-th iterate from `0` agrees with `Z` at every node `i` with `m - r ≤ i`; take `r = m` (`flagScaleVector`, `flagScales`). -/
/-- With chart backgrounds on a band room, the complex flag scales at the test input are the scales of the band determination. -/
theorem flagScales_input_eq_scale {R : PacketRequest m n k b} (E : FlagChartExtension C)
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l)
    (l : Fin m) : flagScales E (T.input z) l = (T.geometry.determination sign j).scale l z := by
  have hz' : z ∈ (T.geometry.determination sign j).domain :=
    T.geometry.domain_inside sign j hz
  let det := T.geometry.determination sign j
  let Z : Fin m → ℂ := fun i => det.scale i z
  have hfree : ∀ l', Z (F.freeNode l') = complexFreePart (T.input z) l' := by
    intro l'
    dsimp [Z, det, BandDetermination.scale]
    rw [det.free_identity z hz' l']
    rw [complexFreePart_input]
  have hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ q, (F.coefficient i q : ℂ) * Z q + E.background (complexOrdinaryPart (T.input z)) i) := by
    intro i hi
    dsimp [Z, det, BandDetermination.scale]
    rw [det.dependency_identity z hz' i hi]
    rw [complexOrdinaryPart_input]
    rw [← hbg i]
  have hvec : flagScaleVector F (E.background (complexOrdinaryPart (T.input z))) (complexFreePart (T.input z)) = Z :=
    flagScaleVector_eq_of_equations F _ _ Z hfree hdep
  have hscales : flagScales E (T.input z) = Z := hvec
  exact congrFun hscales l

end Hilbert16.OneRateLayers

