import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.StateSeams
/-!
# Horizontal phase on the good contours of a path-supply state

On every good contour of a state of the path supply, the horizontal derivative of
the band phase `∂ₓ Im f_{j,j}` is eventually exponentially bounded in the
reference logarithm.
Source: 02-flags.tex:355–364, 389–407, 510–553, 581–597.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The horizontal phase bound `|∂ₓ Im f_{j,j}| ≤ exp (c · referenceLog j)` of the state's angular
geometry (`AngularGeometry.horizontal_phase`), read at the good-contour points. Only an eventual bound
is needed, at any threshold `U`. Source: 02-flags.tex:355–364, 389–407, 510–553, 581–597. -/
theorem exists_state_horizontal_phase {D : PacketData C} (V : PacketPathSupply C D)
    (h : V.History) (sign : Bool) (j : Fin m) :
    ∃ c U : ℝ, ∀ u, U < u →
      |fderiv ℝ
          (fun w => ((((V.state h).family.test ()).geometry.determination sign j).logarithm j w).im)
          (atHeight sign u ((((V.state h).family.test ()).geometry.room sign j).good u)) 1| ≤
        Real.exp (c * ((V.state h).family.test ()).path.referenceLog j u) := by
  obtain ⟨c, U, hG⟩ :=
    ((V.state h).family.test ()).geometry.horizontal_phase sign j
  refine ⟨c, max U (((V.state h).family.test ()).geometry.room sign j).start,
    fun u hu => ?_⟩
  have hU : U < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hs : (((V.state h).family.test ()).geometry.room sign j).start < u :=
    lt_of_le_of_lt (le_max_right _ _) hu
  have hmem : atHeight sign u ((((V.state h).family.test ()).geometry.room sign j).good u)
      ∈ (((V.state h).family.test ()).geometry.room sign j).domain :=
    good_height_mem_band (((V.state h).family.test ()).geometry.room sign j) hs
  have key := hG _ hmem (by rw [atHeight_re]; exact hU)
  rwa [atHeight_re] at key

end Hilbert16.Separation
