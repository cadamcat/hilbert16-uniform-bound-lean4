import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fin.Tuple.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Holomorphic logarithms in the first band

The actual root atlas supplies holomorphic backgrounds. The exact triangular
identities then give holomorphic logarithms throughout each first-band room.
Source: 03-separation.tex:117–120; 04-calculus.tex:141–158,315–336.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Every prescribed first-band logarithm is holomorphic at each point of
its actual room, using the selected root representatives and their lifts.
Source: 03-separation.tex:117–120; 04-calculus.tex:141–158,315–336. -/
theorem firstBand_logarithm_analyticAt {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) {p : Fin m} (hp : p.val = 0)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign p).domain) (l : Fin m) :
    AnalyticAt ℂ ((T.geometry.determination sign p).logarithm l) z := by
  have hroot (atlas : PacketAtlas Tag F n b) (s : Bool)
      (r : (atlas.raw s (PacketLabel.root m)).Representative) :
      AnalyticOnNhd ℂ ((atlas.raw s (PacketLabel.root m)).value r)
        ((atlas.raw s (PacketLabel.root m)).domain r) := by
    intro x hx
    let q := (atlas.root_coverage s r x hx).some
    apply (atlas.central_holomorphic q.representative x q.contains).congr
    filter_upwards [(atlas.central.domain_open q.representative).mem_nhds q.contains,
      ((atlas.raw s (PacketLabel.root m)).domain_open r).mem_nhds hx] with y hy hraw
    exact (atlas.root_identity s ((atlas.raw s (PacketLabel.root m)).tag r) y
      ⟨r, hraw, rfl⟩ ⟨q.representative, hy, q.same_lift⟩).symm
  have hzero (j : Fin m) (hj : j.val = 0) :
      (⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m) = PacketLabel.root m := by
    rcases j with ⟨j, hjlt⟩
    dsimp only at hj
    subst j
    exact congrArg (fun α : Space 0 => (⟨0, α⟩ : PacketLabel m))
      (funext fun i => Fin.elim0 i)
  have hbackgroundRoot (i : Fin m)
      (r : (C.background sign C.firstBand i).Representative) :
      AnalyticOnNhd ℂ ((C.background sign C.firstBand i).value r)
        ((C.background sign C.firstBand i).domain r) := by
    have heq : C.background sign C.firstBand i =
        (C.backgroundAtlas i).raw sign (PacketLabel.root m) := by
      rw [C.background_raw_identity, hzero C.firstBand C.firstBand_zero]
    revert r
    rw [heq]
    exact hroot (C.backgroundAtlas i) sign
  have hinput : AnalyticAt ℂ T.input z := by
    rw [analyticAt_pi_iff]
    intro i
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · apply AnalyticAt.congr (analyticAt_pi_iff.mp
        (T.ordinary.holomorphic z (T.room_ordinary_range hz).1) a)
      apply EventuallyEq.of_eq
      ext w
      simp [PacketTest.input, Fin.append_left]
    · apply AnalyticAt.congr ((analyticAt_pi_iff.mp
        (T.path.freeLog_analytic z (T.geometry.path_domain sign p hz)) c).cexp')
      apply EventuallyEq.of_eq
      ext w
      simp [PacketTest.input, Fin.append_right]
  have hp' : p = C.firstBand := Fin.ext (hp.trans C.firstBand_zero.symm)
  subst p
  let D := T.geometry.determination sign C.firstBand
  have hroomopen : IsOpen (T.geometry.room sign C.firstBand).domain := by
    have hheight : Continuous (signedHeight sign) :=
      continuous_const.mul Complex.continuous_im
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt ((T.geometry.room sign C.firstBand).continuous_lower.comp
        Complex.continuous_re) hheight).inter
        (isOpen_lt hheight ((T.geometry.room sign C.firstBand).continuous_upper.comp
          Complex.continuous_re)))
  have hbackground : ∀ i : Fin m, AnalyticAt ℂ (fun w => D.background w i) z := by
    intro i
    obtain ⟨W, r, hW, hzW, _, hlocal⟩ :=
      (E.background sign C.firstBand i).locally_represented z hz
    have hrep : AnalyticAt ℂ
        ((C.background sign C.firstBand i).value r ∘ T.input) z :=
      (hbackgroundRoot i r (T.input z) (hlocal z ⟨hzW, hz⟩).1).comp hinput
    have hopen : IsOpen (W ∩ (T.geometry.room sign C.firstBand).domain) :=
      hW.inter hroomopen
    have hagree : (fun w => D.background w i) =ᶠ[𝓝 z]
        (C.background sign C.firstBand i).value r ∘ T.input := by
      filter_upwards [hopen.mem_nhds ⟨hzW, hz⟩] with w hw
      rw [← E.background_identity sign C.firstBand i w hw.2]
      simpa only [complexIndependentJet, Function.comp_apply] using
        (hlocal w hw).2 []
    exact hrep.congr hagree.symm
  have htriangular (i : Fin m) (v : Fin m → ℂ) :
      ∑ j, (F.coefficient i j : ℂ) * v j =
        ∑ j ∈ Finset.univ.filter (i < ·), (F.coefficient i j : ℂ) * v j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rfl
    · rw [F.triangular i j (le_of_not_gt h), Complex.ofReal_zero, zero_mul]
  have hlogs : ∀ i : Fin m, AnalyticAt ℂ (D.logarithm i) z := by
    have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
        AnalyticAt ℂ (D.logarithm i) z := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro i hir
        by_cases hi : i ∈ Set.range F.freeNode
        · obtain ⟨j, rfl⟩ := hi
          apply (analyticAt_pi_iff.mp
            (T.path.freeLog_analytic z (T.geometry.path_domain sign C.firstBand hz)) j).congr
          filter_upwards [hroomopen.mem_nhds hz] with w hw
          exact (D.free_identity w (T.geometry.domain_inside sign C.firstBand hw) j).symm
        · have hsum : AnalyticAt ℂ (fun w =>
              ∑ j ∈ Finset.univ.filter (i < ·),
                (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z := by
            apply Finset.analyticAt_fun_sum
            intro j hj
            have hij : i < j := (Finset.mem_filter.mp hj).2
            have hjlt : m - j.val < r := by have := j.isLt; omega
            exact analyticAt_const.mul (ih _ hjlt j rfl).cexp'
          apply (hsum.add (hbackground i)).congr
          filter_upwards [hroomopen.mem_nhds hz] with w hw
          rw [D.dependency_identity w
            (T.geometry.domain_inside sign C.firstBand hw) i hi, htriangular]
          rfl
    intro i
    exact aux (m - i.val) i rfl
  exact hlogs l

end Hilbert16.PackageProofs.HolomorphicProxies
