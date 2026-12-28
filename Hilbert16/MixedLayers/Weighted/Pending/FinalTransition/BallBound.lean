import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionShared
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.BallControls
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Scalar
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Holomorphic final remainders on motion balls -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

def widePres (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) :
    FlagPresentation X.baseExtension :=
  (X.basePres ν hν).withRoomValue (X.wideRoom ν hν true p) (X.wideRoom_open ν hν true p)
    (X.value ν hν true p) (X.wide_analytic ν hν true p)

/-- The wide presentation has exactly the same extraction functions as the original presentation. -/
theorem wide_extract (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (widePres X ν hν p).extract j hj α = (X.pres ν hν true p).extract j hj α := rfl

/-- Uniform zero-section polydiscs control both the value and analyticity of a transition remainder. -/
theorem ball_bound (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ)
    (j : Fin m) (α : Space j.val) (cut : ℝ) (terms : Finset ℝ)
    (rhoZ MZ rho Cshift theta Rej : ℝ) (x0 : ComplexSpace (n + k))
    (U : Set (ComplexSpace (n + k)))
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hMZ : 0 ≤ MZ) (hcut0 : 0 ≤ cut)
    (hsize : (5 / 4) * rho ≤ rhoZ) (hbox : complexOrdinaryPart x0 ∈ X.boxRoom)
    (hzero : ∀ w ∈ X.boxRoom, ∀ u : (Fin (X.basePres ν hν).count → ℂ) × ComplexSpace n,
      (∀ s, ‖u.1 s‖ ≤ rhoZ) → ‖u.2 - w‖ ≤ rhoZ →
        u ∈ X.wideRoom ν hν true p ∧ ‖X.value ν hν true p u‖ ≤ MZ)
    (hterms : ∀ a ∈ terms, a < cut)
    (hcover : ∀ a, a < cut →
      (∃ β, (X.basePres ν hν).Matches (j.val + 1) j.isLt (Fin.snoc α a) β) → a ∈ terms)
    (hRe : rho ≤ Rej) (htheta : 0 ≤ theta * Rej)
    (hReeq : (flagScales X.baseExtension x0 j).re = Rej)
    (hctrl : ∀ y ∈ U,
      complexOrdinaryPart y ∈ X.baseData.ordinaryDomain ∧
      ‖complexOrdinaryPart y - complexOrdinaryPart x0‖ ≤ rho ∧
      (∀ s, j.val ≤ flagFirstIndex ((X.basePres ν hν).exponent s) →
        ‖(X.basePres ν hν).argument s y‖ ≤ rho / 4) ∧
      (∀ s, ‖(X.basePres ν hν).shifted (j.val + 1) s y‖ ≤
        Cshift * Real.exp (theta * Rej)) ∧
      ∀ l, j ≤ l → ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ ≤ rho) :
    let P := widePres X ν hν p
    let Nw := P.matchDegree j.val j.isLt.le α + P.transitionDegree j.val j.isLt α cut + 1
    let dropped := P.droppedPairs j.val j.isLt α cut (P.transitionDegree j.val j.isLt α cut)
    let Cpre := (1 + (4 / 3 : ℝ) ^ P.count) * MZ *
      (max 1 Cshift / rho) ^ Nw * (dropped.card : ℝ)
    let g := fun x => P.extract j.val j.isLt.le α x -
      ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales X.baseExtension x j) *
        P.extract (j.val + 1) j.isLt (Fin.snoc α a) x
    AnalyticOnNhd ℂ g U ∧
      ∀ y ∈ U, ‖g y‖ ≤ Cpre * Real.exp ((theta * Nw) * Rej) *
        Real.exp (-cut * (Rej - rho)) := by
  classical
  intro P Nw dropped Cpre g
  obtain ⟨hdrop, hCst0, htrans⟩ :=
    FlagPresentation.extract_transition_bound_deg_rooms_explicit P j.val j.isLt α cut
  let Cst : ℝ := 1 + (4 / 3 : ℝ) ^ P.count
  have hrhoZ : rho ≤ rhoZ := by linarith
  have harg (y) (hy : y ∈ U) (l : ℕ) (hl : j.val ≤ l) (s : Fin P.count) :
      ‖(P.pointAt l y).1 s‖ ≤ rho / 4 := by
    dsimp only [FlagPresentation.pointAt]
    split_ifs with hs
    · simp only [norm_zero]
      positivity
    · exact (hctrl y hy).2.2.1 s (by change j.val ≤ flagFirstIndex (P.exponent s); dsimp [FlagPresentation.Early] at hs; omega)
  have hpoint (y) (hy : y ∈ U) (l : ℕ) (hl : j.val ≤ l) : P.pointAt l y ∈ P.room := by
    exact (hzero _ hbox (P.pointAt l y)
      (fun s => (harg y hy l hl s).trans (by linarith))
      ((hctrl y hy).2.1.trans hrhoZ)).1
  have hord (y) (hy : y ∈ U) : complexOrdinaryPart y ∈ P.ordinaryDomain := by
    change complexOrdinaryPart y ∈ (X.basePres ν hν).ordinaryDomain
    rw [X.basePres_ordinary ν hν]
    exact (hctrl y hy).1
  refine ⟨?_, ?_⟩
  · intro y hy
    apply AnalyticAt.sub
    · exact P.analyticOnNhd_extract j.val j.isLt.le α y ⟨hord y hy, hpoint y hy _ le_rfl⟩
    · refine Finset.analyticAt_fun_sum terms fun a _ => ?_
      apply AnalyticAt.mul
      · exact (analyticAt_const.mul (analyticOnNhd_flagScales X.baseExtension j y
          (P.ordinaryDomain_chart (hord y hy)))).cexp
      · exact P.analyticOnNhd_extract (j.val + 1) j.isLt (Fin.snoc α a) y
          ⟨hord y hy, hpoint y hy _ (Nat.le_succ _)⟩
  · intro y hy
    let Wshift : ℝ := max 1 (Cshift * Real.exp (theta * Rej))
    have hpoly : ∀ u : (Fin P.count → ℂ) × ComplexSpace n,
        u.2 = (P.pointAt (j.val + 1) y).2 →
        (∀ s, ‖u.1 s - (P.pointAt (j.val + 1) y).1 s‖ ≤ rho) →
        u ∈ P.room ∧ ‖P.value u‖ ≤ MZ := by
      intro u hu hdist
      apply hzero _ hbox u
      · intro s
        have ht := norm_add_le (u.1 s - (P.pointAt (j.val + 1) y).1 s)
          ((P.pointAt (j.val + 1) y).1 s)
        rw [sub_add_cancel] at ht
        linarith [hdist s, harg y hy (j.val + 1) (Nat.le_succ _) s]
      · rw [hu]
        exact (hctrl y hy).2.1.trans hrhoZ
    have hbd := htrans P.room P.room_open P.value P.analytic terms hterms hcover y MZ rho Wshift hrho hrho1
      (le_max_left _ _) hpoly
      (fun s hs => (hctrl y hy).2.2.1 s (by change j.val ≤ flagFirstIndex (P.exponent s); dsimp [FlagPresentation.Current] at hs; omega))
      (fun s => ((hctrl y hy).2.2.2.1 s).trans (le_max_right _ _))
    have hsum : ∑ q ∈ dropped, ‖Complex.exp (-(P.nodeExponent j.val j.isLt (q.1 + q.2) : ℂ) *
        flagScales X.baseExtension y j)‖ ≤
        (dropped.card : ℝ) * Real.exp (-cut * (Rej - rho)) := by
      have hre : Rej - rho ≤ (flagScales X.baseExtension y j).re := by
        have hmove := (hctrl y hy).2.2.2.2 j le_rfl
        have hh := (Complex.abs_re_le_norm (flagScales X.baseExtension y j -
          flagScales X.baseExtension x0 j)).trans hmove
        rw [Complex.sub_re, hReeq] at hh
        linarith [(abs_le.mp hh).1]
      have hnonneg : 0 ≤ (flagScales X.baseExtension y j).re := by linarith
      calc _ ≤ ∑ _q ∈ dropped, Real.exp (-cut * (Rej - rho)) := by
            apply Finset.sum_le_sum
            intro q hq
            rw [sameStage_exp_neg_mul_norm]
            apply Real.exp_le_exp.mpr
            have hn := hdrop q hq
            have hmul := (mul_le_mul_of_nonneg_left hre hcut0).trans
              (mul_le_mul_of_nonneg_right hn hnonneg)
            linarith
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hpow := shift_power_le Cshift theta Rej rho Nw hrho htheta
    have hc : 0 ≤ Cst * MZ := mul_nonneg hCst0 hMZ
    calc ‖g y‖ ≤ Cst * MZ * (Wshift / rho) ^ Nw *
          ∑ q ∈ dropped, ‖Complex.exp (-(P.nodeExponent j.val j.isLt (q.1 + q.2) : ℂ) *
            flagScales X.baseExtension y j)‖ := hbd
      _ ≤ Cst * MZ * ((max 1 Cshift / rho) ^ Nw * Real.exp ((theta * Nw) * Rej)) *
            ((dropped.card : ℝ) * Real.exp (-cut * (Rej - rho))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hpow hc
          · exact hsum
          · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
          · positivity
      _ = _ := by dsimp [Cpre, Cst]; ring

end Hilbert16.MixedLayers.FinalTransitionProof
