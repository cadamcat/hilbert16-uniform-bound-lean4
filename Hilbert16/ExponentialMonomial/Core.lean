import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Formal
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.RealMonomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Packet core of a fixed exponential monomial

Backgrounds, logarithms, cutoffs and the real regime are the original ones.
The central function is the first-band monomial, and the formal leaf array is
its leading single exponent.
Source: 04-calculus.tex:141–158,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem packetRequest_refines_refl (R : PacketRequest m n k b) : R.Refines R :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ hu => hu, le_rfl, fun _ => le_rfl,
    fun _ ht => ht, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

/-- A child off the displayed path has the zero raw function. -/
theorem monomialRaw_absent (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (j : Fin m) (α : Space j.val) (a : ℝ)
    (hnot : a ∉ leadingChildren γ sign j α) :
    monomialRaw C γ sign (PacketLabel.child j α a) = constantLifted Tag (n + k) 0 := by
  classical
  set β : PacketLabel m := PacketLabel.child j α a
  have hlen : β.1.val = j.val + 1 := rfl
  have hne0 : β.1.val ≠ 0 := by
    rw [hlen]
    omega
  have hspec : rawSpec γ β = .constant 0 := by
    by_cases hm : β.1.val = m
    · have hleaf : castLeaf β hm ≠ γ := by
        intro hcast
        apply hnot
        have hpath : onExponentPath γ j α := by
          intro i
          have hidx :
              Fin.cast hm.symm ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ = Fin.castSucc i := by
            apply Fin.ext
            rfl
          have hcoord := congrFun hcast ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
          simpa [castLeaf, β, hidx, child_coord_castSucc] using hcoord
        rw [leadingChildren_onPath γ sign j α hpath]
        have hidx : Fin.cast hm.symm j = Fin.last j.val := by
          apply Fin.ext
          rfl
        have ha : a = γ j := by
          simpa [castLeaf, β, hidx, child_coord_last] using congrFun hcast j
        exact ha ▸ Set.mem_singleton (γ j)
      have hm0 : m ≠ 0 := fun hz => hne0 (hm.trans hz)
      rw [rawSpec, if_neg hne0, dif_pos hm]
      simp [hleaf]
    · have hagree : ¬ labelAgrees γ β := by
        intro hagree
        apply hnot
        have hpath : onExponentPath γ j α := by
          intro i
          have hcoord := hagree (Fin.castSucc i)
          have hfin :
              (⟨(Fin.castSucc i).val,
                Nat.lt_of_lt_of_le (Fin.castSucc i).isLt
                  (Nat.le_of_lt_succ β.1.isLt)⟩ : Fin m) =
                ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ := by
            apply Fin.ext
            simp [Fin.val_castSucc]
          simpa [β, child_coord_castSucc, hfin] using hcoord
        rw [leadingChildren_onPath γ sign j α hpath]
        have ha : a = γ j := by
          have hcoord := hagree (Fin.last j.val)
          have hfin :
              (⟨(Fin.last j.val).val,
                Nat.lt_of_lt_of_le (Fin.last j.val).isLt
                  (Nat.le_of_lt_succ β.1.isLt)⟩ : Fin m) = j := by
            apply Fin.ext
            simp [Fin.val_last, hlen]
          simpa [β, child_coord_last, hfin] using hcoord
        exact ha ▸ Set.mem_singleton (γ j)
      simp [rawSpec, hne0, hm, hagree]
  simp [monomialRaw, hspec]

private theorem nonempty_same_representative {d : ℕ}
    {g c : LiftedFunction Tag d} (h : g = c) (r : g.Representative) {x : ComplexSpace d}
    (hx : x ∈ g.domain r) : Nonempty (RepresentativeAt c (g.tag r) x) := by
  subst h
  exact ⟨r, hx, rfl⟩

private theorem values_same_representative {d : ℕ}
    {g target : LiftedFunction Tag d} (h : g = target) {lift : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt g lift x) (s : RepresentativeAt target lift x) :
    r.value = s.value := by
  subst h
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

private theorem value_of_raw_eq {d : ℕ} {g k : LiftedFunction Tag d} (h : g = k)
    (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = k.value (cast (congrArg LiftedFunction.Representative h) r) x := by
  subst h
  rfl

def monomialCore (C : PacketCore Tag F n b) (γ : Space m) : PacketCore Tag F n b :=
  { C with
    tree := leadingTree γ
    raw := monomialRaw C γ
    raw_independent := monomialRaw_independent C γ
    central := currentMonomial C γ
    central_holomorphic := currentMonomial_holomorphic C γ
    root_coverage := by
      intro sign r x hx
      exact nonempty_same_representative (monomialRaw_root C γ sign) r hx
    root_identity := by
      intro sign lift x r s
      exact values_same_representative (monomialRaw_root C γ sign) r s
    coefficient := fun sign ν => leadingCoefficient γ ν sign
    terminal_identity := by
      intro sign ν r x _ _
      have hm : m ≠ 0 := by
        have hlt := C.firstBand.isLt
        omega
      rw [value_of_raw_eq (monomialRaw_leaf C γ ν sign hm)]
      simp [constantLifted, leadingCoefficient]
    absent_raw := by
      intro sign j α a hnot r x _hx
      rw [value_of_raw_eq (monomialRaw_absent C γ sign j α a hnot)]
      simp [constantLifted]
    realCentral := fun x hx => realMonomialAt C γ x hx
    realRawRoot := by
      intro sign x hx
      rw [monomialRaw_root]
      exact ⟨realMonomialAt C γ x hx⟩
    realFunction := realMonomialFunction C γ
    realFunction_analytic := realMonomialFunction_analytic C γ
    realFunction_identity := fun x hx => realMonomialAt_realFunction C γ x hx
    PrimitiveLift := Tag
    primitiveLift := id }

/-- The monomial core keeps the original background chart and real regime. -/
theorem monomialRestriction (C : PacketCore Tag F n b) (γ : Space m) :
    PacketRestriction C (monomialCore C γ) where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := subset_rfl
  cofinal := by
    intro R
    refine ⟨R, packetRequest_refines_refl R, ?_⟩
    intro T
    exact Filter.Eventually.of_forall fun q => T.point_admissible q

/-- The central monomial is the normalization formula on its original rooms. -/
theorem monomialCentralFormula (C : PacketCore Tag F n b) (γ : Space m) :
    PacketCentralFormula C (monomialCore C γ)
      (PacketFormula.normalization true C.firstBand (fun i => -γ i)) where
  restriction := monomialRestriction C γ
  local_formula := currentMonomial_local_formula C γ

theorem monomialCore_freeDomain (C : PacketCore Tag F n b) (γ : Space m) :
    (monomialCore C γ).freeDomain = C.freeDomain := rfl

theorem monomialCore_real_identity (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ (monomialCore C γ).realDomain) :
    ((monomialCore C γ).realCentral x hx).value =
      Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp (C.realLogarithm x hx i).value) :=
  realMonomialAt_value C γ x hx

theorem monomialCore_formal (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    ((monomialCore C γ).tree.array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((constantUnit m n b) sign).toHahnSeries :=
  leadingArray_formal γ sign

end Hilbert16.ExponentialMonomial
