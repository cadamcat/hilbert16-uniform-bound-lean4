import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Separation.ChildRequest
/-!
# The background children's coefficients are defined near the germ

Below the truncation bound of any band's exponent, the background trees have finitely many
zero-prefix children at a band; their primitive coefficients are defined on one neighbourhood of
the germ point.
Source: 03-separation.tex:93–94,1080–1087,1146–1162.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- For one sign, the union over the bands `q` and the atlases `l` of the children of the zero
prefix below the bound of `q` is finite, since each such set is finite. -/
private theorem zeroPrefix_children_finite (C : PacketCore Tag F n b) (p : Fin m)
    (ell : Space m) (sign : Bool) :
    (⋃ (q : Fin m) (l : Fin m), (C.backgroundAtlas l).tree.children sign p 0 ∩
      Set.Iic (max 0 (childBudget (ell q)) + 1)).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun l =>
    (C.backgroundAtlas l).tree.children_left_finite sign p 0 _

/-- Near the germ point, the primitive coefficients at the zero-prefix background children of a
band, below the truncation bound of any band's exponent, are defined.
Source: 03-separation.tex:93–94,1080–1087,1146–1162. -/
theorem background_children_room_eventually (C : PacketCore Tag F n b) (p : Fin m)
    (ell : Space m) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ (q l : Fin m) sign c,
      c ∈ (C.backgroundAtlas l).tree.children sign p 0 →
      c ≤ max 0 (childBudget (ell q)) + 1 →
      z ∈ (C.coefficient sign (Function.update (0 : Space m) p c)).domain := by
  have hev : ∀ sign : Bool, ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
      ∀ c ∈ (⋃ (q : Fin m) (l : Fin m), (C.backgroundAtlas l).tree.children sign p 0 ∩
        Set.Iic (max 0 (childBudget (ell q)) + 1)),
        z ∈ (C.coefficient sign (Function.update (0 : Space m) p c)).domain := by
    intro sign
    refine (Filter.eventually_all_finite (zeroPrefix_children_finite C p ell sign)).mpr ?_
    intro c _
    exact Filter.eventually_mem_set.mpr
      ((C.coefficient sign (Function.update (0 : Space m) p c)).domain_open.mem_nhds
        (C.coefficient sign (Function.update (0 : Space m) p c)).contains_germ)
  filter_upwards [Filter.eventually_all.mpr hev] with z hz
  intro q l sign c hc hbound
  exact hz sign c (Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨l, hc, Set.mem_Iic.2 hbound⟩⟩)

end Hilbert16.Separation
