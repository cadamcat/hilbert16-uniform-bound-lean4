import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RootTargets.RootPacket
/-!
At the first band every determination logarithm is holomorphic on the room:
the first-band backgrounds are actual holomorphic roots, the free logarithms
are holomorphic, and the triangular flag equations involve only strictly
later indices.
Source: 03-separation.tex:117–120; 04-calculus.tex:141–158, 315–336.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/- Proof sketch.
1. Background: `p = C.firstBand` (`Fin.ext`, `hp`, `C.firstBand_zero`). By
   `(E.background sign p l).locally_represented z hz` and openness of the room
   domain, `(E.background sign p l).jet []` agrees near `z` with
   `(C.background sign p l).value r ∘ T.input`, which is analytic at `z` by
   `Hilbert16.PacketCalculus.first_background_analytic` and
   `Hilbert16.RootTargets.packetInput_analytic` (with `T.full_ordinary_range`
   and `T.geometry.path_domain`). `E.background_identity` turns this into
   analyticity of `fun w => (T.geometry.determination sign p).background w l`.
2. Strong downward induction on `m - l.val`, as in
   `Hilbert16.PacketCalculus.triangular_scales_analytic`: free nodes by
   `free_identity` and `T.path.freeLog_analytic`; dependent nodes by
   `dependency_identity` (on the open room domain, inside
   `T.geometry.domain_inside`) and `Hilbert16.PacketCalculus.triangular_sum`. -/
/-- First-band determination logarithms are holomorphic on the room.
Source: 03-separation.tex:117–120; 04-calculus.tex:141–158, 315–336. -/
theorem firstBand_logarithm_analyticAt {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) {p : Fin m} (hp : p.val = 0) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).domain) (l : Fin m) :
    AnalyticAt ℂ ((T.geometry.determination sign p).logarithm l) z := by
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
    obtain ⟨W, r, hW, hzW, htag, hlocal⟩ :=
      (E.background sign C.firstBand i).locally_represented z hz
    have hrep : AnalyticAt ℂ
        ((C.background sign C.firstBand i).value r ∘ T.input) z := by
      apply (Hilbert16.PacketCalculus.first_background_analytic C sign i r
        (T.input z) (hlocal z ⟨hzW, hz⟩).1).comp
      exact Hilbert16.RootTargets.packetInput_analytic
        (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign C.firstBand hz)
    have hopen : IsOpen (W ∩ (T.geometry.room sign C.firstBand).domain) :=
      hW.inter hroomopen
    have hagree : (fun w => D.background w i) =ᶠ[𝓝 z]
        (C.background sign C.firstBand i).value r ∘ T.input := by
      filter_upwards [hopen.mem_nhds ⟨hzW, hz⟩] with w hw
      rw [← E.background_identity sign C.firstBand i w hw.2]
      simpa only [complexIndependentJet, Function.comp_apply] using
        (hlocal w hw).2 []
    exact hrep.congr hagree.symm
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
          have hsumBG := hsum.add (hbackground i)
          apply hsumBG.congr ?_
          filter_upwards [hroomopen.mem_nhds hz] with w hw
          rw [D.dependency_identity w
            (T.geometry.domain_inside sign C.firstBand hw) i hi]
          rw [Hilbert16.PacketCalculus.triangular_sum]
          rfl
    intro i
    exact aux (m - i.val) i rfl
  exact hlogs l

end Hilbert16.Separation
