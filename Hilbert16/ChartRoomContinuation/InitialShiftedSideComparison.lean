import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Barrier comparison from the first side phase level -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The side barrier decreases from the first side phase level to any
larger height in the angular range with phase at most a right angle.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialSetup_barrier_strictAntiOn_above_level_one
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) {u v : ℝ} (late : T.S0 < u)
    (height : |v| ≤ 2 / P.rate j u) (phase : th (D sign j) sign j u v ≤ Real.pi / 2) :
    StrictAntiOn (fun t => ((D sign j).barrier j T.w T.K (atHeight sign u t)).re)
      (Icc (T.lroot sign j 1 u) v) := by
  let θ := th (D sign j) sign j u
  let a := T.lroot sign j 1 u
  obtain ⟨aPositive, _, aLevel⟩ := T.lroot_spec sign j 1 late
  have aPhase : 0 ≤ θ a := by
    change 0 ≤ th (D sign j) sign j u (T.lroot sign j 1 u)
    rw [aLevel]
    exact Real.arccos_nonneg _
  have levelNonnegative := (T.level_pos late j 1).le
  have levelAtMost := (T.level_le late j 1).trans (by norm_num : (1 / 100 : ℝ) ≤ 1)
  have aCos : Real.cos (θ a) = T.ε j / (2 * P.rate j u) := by
    change Real.cos (th (D sign j) sign j u (T.lroot sign j 1 u)) = _
    rw [aLevel, Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans levelNonnegative) levelAtMost]
    rfl
  apply barrier_strictAntiOn (T.reg late) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
    (T.ε_pos j).le sign j T.hK2 T.hK4
  intro t ht
  have tNonnegative : 0 ≤ t := aPositive.le.trans ht.1
  have tHeight : |t| ≤ 2 / P.rate j u := by
    rw [abs_of_nonneg tNonnegative]
    exact ht.2.trans ((le_abs_self v).trans height)
  have lowerPhase : θ a ≤ θ t :=
    (T.th_le_iff late sign le_rfl (T.abs_lroot_le sign j 1 late) tHeight).2 ht.1
  have upperPhase : θ t ≤ Real.pi / 2 :=
    ((T.th_le_iff late sign le_rfl tHeight height).2 ht.2).trans phase
  refine ⟨tHeight, tNonnegative, upperPhase, ?_⟩
  rw [← aCos]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨aPhase, lowerPhase.trans (upperPhase.trans (by linarith [Real.pi_pos]))⟩
    ⟨aPhase.trans lowerPhase, upperPhase.trans (by linarith [Real.pi_pos])⟩ lowerPhase

#print axioms initialSetup_barrier_strictAntiOn_above_level_one

end Hilbert16.FramePolynomial.ChartRoomAssembly
