import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestAngularVerticalCover
import Hilbert16.CleanRoom.Tools.RetestOldFamilyLowerOrder
import Hilbert16.CleanRoom.Tools.RetestOrdinaryTaylorFromFamily
/-! # Finite ordinary Taylor control of a restricted old history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι : Type}

/-- The order-zero value estimate is the first-order estimate with the
bounded first-order term retained in the error. -/
theorem ControlledPacketTests.ordinaryTaylorControl_zero_of_paid_one
    (A : ControlledPacketTests F b W ι) (jet : 1 ≤ W.jetOrder) (taylor : 1 ≤ W.taylorOrder) :
    Nonempty (OrdinaryTaylorControl A 0) := by
  obtain ⟨D⟩ := A.ordinaryTaylorControl_of_paid_order 1 Nat.one_pos jet taylor
  obtain ⟨V,hV,height⟩ := A.exists_uniformHeight
  let C := (V+1)*D.constant
  refine ⟨⟨C,mul_pos (by linarith) D.constant_positive,D.smallJets,?_,?_,?_⟩⟩
  · intro i j a ha u hu hf
    exact (D.real_jet_bound i j a (ha.trans (by omega)) u hu hf).trans (by dsimp [C]; nlinarith [D.constant_positive,hV])
  · intro L i j a ha hle
    omega
  · intro i sign band j u v inside hf
    let ref := fun w : ℝ => ((A.test i).ordinary.real_reference w j : ℝ)
    let refC := fun w : ℝ => (ref w : ℂ)
    let f := (A.test i).ordinary.value ((u : ℂ)+Complex.I*v) j
    have real : (u : ℂ) ∈ (A.test i).ordinary.domain := by
      obtain ⟨l,hl⟩ := (A.test i).geometry.verticalCover sign band u v inside 0 left_mem_uIcc
      simpa using ((A.test i).room_ordinary_range hl).1
    have first := D.real_jet_bound i j 1 le_rfl u real hf
    change ‖realJet 1 refC u‖ ≤ _ at first
    have err := D.comparison i sign band j u v inside hf
    change ‖f-realTaylor 1 refC u v‖ ≤ D.constant*|v|^2 at err
    have diff : realTaylor 1 refC u v - realTaylor 0 refC u v = (Complex.I*(v : ℂ))*realJet 1 refC u := by
      simp [realTaylor,Finset.sum_range_succ,realJet]
    have normdiff : ‖realTaylor 1 refC u v - realTaylor 0 refC u v‖ ≤ D.constant*|v| := by
      rw [diff,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left first (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hv : |v| < V := by
      simpa using height i sign band ((u : ℂ)+Complex.I*v) inside
    change ‖f-realTaylor 0 refC u v‖ ≤ C*|v|^1
    calc
      _ = ‖(f-realTaylor 1 refC u v)+(realTaylor 1 refC u v-realTaylor 0 refC u v)‖ := by congr 1; ring
      _ ≤ ‖f-realTaylor 1 refC u v‖+‖realTaylor 1 refC u v-realTaylor 0 refC u v‖ := norm_add_le _ _
      _ ≤ D.constant*|v|^2+D.constant*|v| := add_le_add err normdiff
      _ ≤ C*|v|^1 := by
        rw [pow_one]
        calc
          _ = (|v|+1)*D.constant*|v| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) D.constant_positive.le) (abs_nonneg _)

/-- The larger original family may pay for the ordinary Taylor order
before it is read at the requested smaller ordinary jet order. -/
def OrdinaryTaylorControl.restrict_refinement {A : ControlledPacketTests F b W ι}
    {B : ControlledPacketTests F b R ι} (h : R.Refines W)
    (tests : ∀ i, B.test i = (A.test i).weaken h) {M : ℕ}
    (D : OrdinaryTaylorControl A M) : OrdinaryTaylorControl B M where
  constant := D.constant
  constant_positive := D.constant_positive
  smallJets := D.smallJets
  real_jet_bound := by
    intro i j a ha u hu hf
    rw [tests i] at hu hf ⊢
    exact D.real_jet_bound i j a ha u hu ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf)
  positive_jet_small := by
    intro L i j a ha hM u hu hf window
    rw [tests i] at hu hf window ⊢
    exact D.positive_jet_small L i j a ha hM u hu ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf) window
  comparison := by
    intro i sign band j u v inside hf
    rw [tests i] at inside hf ⊢
    exact D.comparison i sign band j u v ((A.test i).weaken_domain_subset h inside)
      ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf)

#print axioms ControlledPacketTests.ordinaryTaylorControl_zero_of_paid_one
#print axioms OrdinaryTaylorControl.restrict_refinement

end Hilbert16.Blueprint
