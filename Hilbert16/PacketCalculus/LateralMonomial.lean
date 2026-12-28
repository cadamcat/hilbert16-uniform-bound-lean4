import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.RealMonomial
import Hilbert16.PacketCalculus.TailScaleIndependence
import Hilbert16.PacketCalculus.TriangularAnalytic
/-!
# Agreement of lateral current scales

Actual first-band backgrounds on either side are representatives of the
same background-atlas central germ. Their equality and the triangular flag
identities force agreement of all current scales on genuine common rooms.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual first-band backgrounds on the two sides use one background
atlas root and hence have equal values at matching lifted points.
Source: 04-calculus.tex:90–100,141–158. -/
theorem first_background_values (C : PacketCore Tag F n b) (sign sign' : Bool)
    (i : Fin m) (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (C.background sign C.firstBand i) lift x)
    (s : RepresentativeAt (C.background sign' C.firstBand i) lift x) : r.value = s.value := by
  have heq (t : Bool) : C.background t C.firstBand i =
      (C.backgroundAtlas i).raw t (PacketLabel.root m) := by
    rw [C.background_raw_identity, zero_prefix_root C.firstBand C.firstBand_zero]
  revert r s
  rw [heq sign, heq sign']
  intro r s
  let q := ((C.backgroundAtlas i).root_coverage sign r.representative x r.contains).some
  let t : RepresentativeAt (C.backgroundAtlas i).central lift x :=
    ⟨q.representative, q.contains, q.same_lift.trans r.same_lift⟩
  exact ((C.backgroundAtlas i).root_identity sign lift x r t).trans
    ((C.backgroundAtlas i).root_identity sign' lift x s t).symm

/-- The exponentials of logarithms are uniquely determined by their free
scale values and current backgrounds. No logarithm branch equality is needed.
Source: 04-calculus.tex:315–336. -/
theorem triangular_scales_unique (L L' B B' : Fin m → ℂ)
    (hfree : ∀ l, Complex.exp (L (F.freeNode l)) = Complex.exp (L' (F.freeNode l)))
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = (∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l)) + B i)
    (hdep' : ∀ i, i ∉ Set.range F.freeNode →
      L' i = (∑ l, (F.coefficient i l : ℂ) * Complex.exp (L' l)) + B' i)
    (hB : B = B') (i : Fin m) : Complex.exp (L i) = Complex.exp (L' i) := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      Complex.exp (L i) = Complex.exp (L' i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        exact hfree l
      · apply congrArg Complex.exp
        rw [hdep i hi, hdep' i hi, hB, triangular_sum, triangular_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hlt : m - l.val < r := by have := l.isLt; omega
        rw [ih _ hlt l rfl]
  exact aux (m - i.val) i rfl

namespace CurrentRoom

variable {C : PacketCore Tag F n b} {sign sign' : Bool}

/-- Common first-band rooms have the same actual scales on both lateral
sides when their primitive determinations match. -/
theorem first_scales_overlap (R : CurrentRoom C sign C.firstBand)
    (S : CurrentRoom C sign' C.firstBand) (h : R.lift = S.lift) (i : Fin m) :
    Set.EqOn (fun x => Complex.exp ((C.logarithm sign C.firstBand i).value (R.logarithm i) x))
      (fun x => Complex.exp ((C.logarithm sign' C.firstBand i).value (S.logarithm i) x))
      (R.domain ∩ S.domain) := by
  intro x hx
  apply triangular_scales_unique
    (fun i => (C.logarithm sign C.firstBand i).value (R.logarithm i) x)
    (fun i => (C.logarithm sign' C.firstBand i).value (S.logarithm i) x)
    (fun i => (C.background sign C.firstBand i).value (R.background i) x)
    (fun i => (C.background sign' C.firstBand i).value (S.background i) x)
  · intro l
    exact ((R.flag_equations x hx.1).1 l).trans ((S.flag_equations x hx.2).1 l).symm
  · exact (R.flag_equations x hx.1).2
  · exact (S.flag_equations x hx.2).2
  · funext l
    exact first_background_values C sign sign' l R.lift x
      (R.backgroundAt x hx.1 l)
      ⟨S.background l, ((S.mem_domain x).mp hx.2).2 l,
        (S.background_lift l).trans h.symm⟩

/-- The literal current monomial is independent of the lateral side on
every genuine common first-band room. Source: 04-calculus.tex:315–354. -/
theorem first_monomial_overlap (R : CurrentRoom C sign C.firstBand)
    (S : CurrentRoom C sign' C.firstBand) (h : R.lift = S.lift) (γ : Space m) :
    Set.EqOn (R.monomialValue γ) (S.monomialValue γ) (R.domain ∩ S.domain) := by
  intro x hx
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : ℂ => (γ i : ℂ) * z) (R.first_scales_overlap S h i hx)

/-- The common-room identity is an equality of ambient germs, before any
path or derivative is substituted. -/
theorem first_monomial_germ (R : CurrentRoom C sign C.firstBand)
    (S : CurrentRoom C sign' C.firstBand) (h : R.lift = S.lift) (γ : Space m)
    (x : ComplexSpace (n + k)) (hx : x ∈ R.domain ∩ S.domain) :
    R.monomialValue γ =ᶠ[𝓝 x] S.monomialValue γ := by
  filter_upwards [(R.domain_open.inter S.domain_open).mem_nhds hx] with y hy
  exact R.first_monomial_overlap S h γ hy

end CurrentRoom

/-- Sign-symmetric first-band current monomial: representatives may come from
either lateral sign of the first band, identified on overlaps by
`CurrentRoom.first_monomial_overlap`.
Source: 04-calculus.tex:315–354. -/
def symmetricMonomial (C : PacketCore Tag F n b) (γ : Space m) :
    LiftedFunction Tag (n + k) where
  Representative := Σ sign : Bool, CurrentRoom C sign C.firstBand
  tag := fun R => R.2.lift
  domain := fun R => R.2.domain
  domain_open := fun R => R.2.domain_open
  value := fun R => R.2.monomialValue γ
  smooth := fun R => R.2.monomial_smooth γ
  overlap := fun R S h => R.2.first_monomial_overlap S.2 h γ

theorem symmetricMonomial_holomorphic (C : PacketCore Tag F n b) (γ : Space m)
    (R : (symmetricMonomial C γ).Representative) :
    AnalyticOnNhd ℂ ((symmetricMonomial C γ).value R) ((symmetricMonomial C γ).domain R) :=
  R.2.first_monomial_analytic γ

theorem symmetricMonomial_independent (C : PacketCore Tag F n b) (γ : Space m) :
    (symmetricMonomial C γ).IndependentBefore (fun l => (F.freeNode l).val) 0 := by
  have hzero : ∀ i, i < C.firstBand → γ i = 0 := by
    intro i hi
    have hval : i.val < C.firstBand.val := (Fin.lt_def).mp hi
    rw [C.firstBand_zero] at hval
    exact (Nat.not_lt_zero _ hval).elim
  intro R x y hx hy ordinary free
  have h := R.2.tail_monomial_independent γ hzero x y hx hy ordinary
  rw [C.firstBand_zero] at h
  exact h free

def realSymmetricMonomialAt (C : PacketCore Tag F n b) (γ : Space m) (x : Space (n + k))
    (hx : x ∈ C.realDomain) :
    RepresentativeAt (symmetricMonomial C γ) (C.realLift x) (fun j => (x j : ℂ)) :=
  ⟨⟨true, realCurrentRoom C x hx⟩, realCurrentRoom_contains C x hx, rfl⟩

theorem realSymmetricMonomialAt_value (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) :
    (realSymmetricMonomialAt C γ x hx).value =
      Complex.exp (-∑ i, (γ i : ℂ) * Complex.exp (C.realLogarithm x hx i).value) := rfl

theorem realSymmetricMonomialAt_realFunction (C : PacketCore Tag F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ C.realDomain) :
    (realSymmetricMonomialAt C γ x hx).value = realMonomialFunction C γ x :=
  realMonomialAt_realFunction C γ x hx

theorem symmetricMonomial_local_coverage {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (γ : Space m) :
    ∀ z ∈ (T.geometry.room sign C.firstBand).domain,
      ∃ (W : Set ℂ) (r : (symmetricMonomial C γ).Representative),
        IsOpen W ∧ z ∈ W ∧ (symmetricMonomial C γ).tag r = E.lift sign C.firstBand ∧
          ∀ w ∈ W ∩ (T.geometry.room sign C.firstBand).domain,
            T.input w ∈ (symmetricMonomial C γ).domain r := by
  intro z hz
  obtain ⟨W, r, hW, hzW, htag, hrep⟩ := bandMonomial_local_coverage E sign C.firstBand γ z hz
  exact ⟨W, ⟨sign, r⟩, hW, hzW, htag, hrep⟩

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.first_background_values
#print axioms Hilbert16.PacketCalculus.triangular_scales_unique
#print axioms Hilbert16.PacketCalculus.CurrentRoom.first_scales_overlap
#print axioms Hilbert16.PacketCalculus.CurrentRoom.first_monomial_overlap
#print axioms Hilbert16.PacketCalculus.CurrentRoom.first_monomial_germ
#print axioms Hilbert16.PacketCalculus.symmetricMonomial
#print axioms Hilbert16.PacketCalculus.symmetricMonomial_holomorphic
#print axioms Hilbert16.PacketCalculus.symmetricMonomial_independent
#print axioms Hilbert16.PacketCalculus.symmetricMonomial_local_coverage
