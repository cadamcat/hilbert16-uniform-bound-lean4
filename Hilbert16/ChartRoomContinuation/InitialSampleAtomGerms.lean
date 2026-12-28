import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagLogFree
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Local germs of chart atoms at a retained sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open scoped Topology

/-- Two chart determinations with the same free logarithms at the common
input have the same logarithm germs there. Each free logarithm exponentiates
to its coordinate, so its difference from the other branch vanishes on a
neighbourhood of the input. Source: `04-calculus.tex:141–158,223–241,663–694`. -/
private theorem chartLogarithms_same_germ
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {a b' : FlagLift F} {x : ComplexSpace (n + k)}
    (ha : x ∈ flagLogDomain E a) (hb : x ∈ flagLogDomain E b')
    (same : ∀ l, flagLogarithms E a x (F.freeNode l) = flagLogarithms E b' x (F.freeNode l))
    (j : Fin m) : (fun y => flagLogarithms E a y j) =ᶠ[𝓝 x] fun y => flagLogarithms E b' y j := by
  have coord (t : FlagLift F) (y : ComplexSpace (n + k)) (l : Fin k) :
      flagLogarithms E t y (F.freeNode l) = flagFreeLog t y l :=
    flagLogVector_free F _ _ l
  have free (l : Fin k) : (fun y => flagFreeLog a y l) =ᶠ[𝓝 x] fun y => flagFreeLog b' y l := by
    let f := fun y => flagLogarithms E a y (F.freeNode l)
    let g := fun y => flagLogarithms E b' y (F.freeNode l)
    have cf : ContinuousAt f x :=
      ((analyticOnNhd_flagLogarithms E a (F.freeNode l)) x ha).continuousAt
    have cg : ContinuousAt g x :=
      ((analyticOnNhd_flagLogarithms E b' (F.freeNode l)) x hb).continuousAt
    have gap : ContinuousAt (fun y => (f y - g y).im) x :=
      Complex.continuous_im.continuousAt.comp (cf.sub cg)
    have center : (f x - g x).im ∈ Ioo (-Real.pi) Real.pi := by
      change (flagLogarithms E a x (F.freeNode l) - flagLogarithms E b' x (F.freeNode l)).im ∈ _
      rw [same l, sub_self, Complex.zero_im]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
    filter_upwards [(isOpen_flagLogDomain E a).mem_nhds ha,
      (isOpen_flagLogDomain E b').mem_nhds hb,
      gap.eventually_mem (isOpen_Ioo.mem_nhds center)] with y hya hyb close
    have expEq : Complex.exp (f y) = Complex.exp (g y) := by
      change Complex.exp (flagLogarithms E a y (F.freeNode l)) =
        Complex.exp (flagLogarithms E b' y (F.freeNode l))
      rw [coord, coord, exp_flagFreeLog a hya.1, exp_flagFreeLog b' hyb.1]
    have diff : f y - g y = 0 := by
      rw [← Complex.log_exp close.1 close.2.le, Complex.exp_sub, expEq,
        div_self (Complex.exp_ne_zero _), Complex.log_one]
    rw [← coord a, ← coord b']
    exact sub_eq_zero.mp diff
  filter_upwards [eventually_all.mpr free] with y equal
  change flagLogVector F (E.background (complexOrdinaryPart y)) (flagFreeLog a y) j =
    flagLogVector F (E.background (complexOrdinaryPart y)) (flagFreeLog b' y) j
  rw [funext equal]

/-- At a sample retained by both packet evaluations, the actual initial-chart
atoms have the same germ when the input and free logarithms agree.
Source: `04-calculus.tex:141–158,223–241,663–694`. -/
theorem initialSampleAtom_same_germ
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (hm : 0 < m)
    {R₀ R : PacketRequest m n k b} {T : PacketTest F n b R₀} {U : PacketTest F n b R} :
    let Core := initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl
    ∀ (old : PacketEvaluation Core T) (next : PacketEvaluation Core U)
      (a : PacketAtom Core) (z : ℂ),
      z ∈ a.domain old → z ∈ a.domain next → T.input z = U.input z →
      T.path.freeLog z = U.path.freeLog z →
      ∀ (r : RepresentativeAt a.function ((a.evaluation old).lift) (T.input z))
        (s : RepresentativeAt a.function ((a.evaluation next).lift) (U.input z)),
        a.function.value r.representative =ᶠ[𝓝 (T.input z)] a.function.value s.representative := by
  intro Core old next a z hzold hznext input free r s
  cases a with
  | raw sign label => exact EventuallyEq.rfl
  | backgroundRaw l sign label => exact EventuallyEq.rfl
  | background sign j l => exact EventuallyEq.rfl
  | cutoff c => exact Empty.elim c
  | logarithm sign j l =>
    have rTag : r.representative = old.lift sign j :=
      r.same_lift.trans (old.logarithm_lift sign j l)
    have sTag : s.representative = next.lift sign j :=
      s.same_lift.trans (next.logarithm_lift sign j l)
    have domOld : T.input z ∈ flagLogDomain E (old.lift sign j) := rTag ▸ r.contains
    have domNext : T.input z ∈ flagLogDomain E (next.lift sign j) := by
      rw [input]
      exact sTag ▸ s.contains
    have oldValue (v : Fin k) :
        flagLogarithms E (old.lift sign j) (T.input z) (F.freeNode v) = T.path.freeLog z v := by
      obtain ⟨rep, value⟩ := (old.logarithm sign j (F.freeNode v)).sample_representative hzold
      have tag : rep.representative = old.lift sign j :=
        rep.same_lift.trans (old.logarithm_lift sign j (F.freeNode v))
      have agreement := (value []).symm.trans (old.logarithm_identity sign j (F.freeNode v) z hzold)
      change flagLogarithms E rep.representative (T.input z) (F.freeNode v) = _ at agreement
      rw [tag] at agreement
      exact agreement.trans ((T.geometry.determination sign j).free_identity z
        (T.geometry.domain_inside sign j hzold) v)
    have nextValue (v : Fin k) :
        flagLogarithms E (next.lift sign j) (U.input z) (F.freeNode v) = U.path.freeLog z v := by
      obtain ⟨rep, value⟩ := (next.logarithm sign j (F.freeNode v)).sample_representative hznext
      have tag : rep.representative = next.lift sign j :=
        rep.same_lift.trans (next.logarithm_lift sign j (F.freeNode v))
      have agreement := (value []).symm.trans (next.logarithm_identity sign j (F.freeNode v) z hznext)
      change flagLogarithms E rep.representative (U.input z) (F.freeNode v) = _ at agreement
      rw [tag] at agreement
      exact agreement.trans ((U.geometry.determination sign j).free_identity z
        (U.geometry.domain_inside sign j hznext) v)
    have same (v : Fin k) :
        flagLogarithms E (old.lift sign j) (T.input z) (F.freeNode v) =
          flagLogarithms E (next.lift sign j) (T.input z) (F.freeNode v) := by
      rw [oldValue, input, nextValue, free]
    change (fun y => flagLogarithms E r.representative y l)
      =ᶠ[𝓝 (T.input z)] (fun y => flagLogarithms E s.representative y l)
    rw [rTag, sTag]
    exact chartLogarithms_same_germ E domOld domNext same l

#print axioms initialSampleAtom_same_germ

end Hilbert16.FramePolynomial.ChartRoomAssembly
