import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeJetsFromVertical
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.VertCalc
/-! # Horizontal jets of free inputs on the selected chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The selected chart's polynomial vertical jets give the horizontal
free-input jets at the same point. The bound is exponential in the real
reference logarithm, with exponent factor three.
Source: `02-flags.tex:389–407` and `04-calculus.tex:46–57`. -/
theorem initialFreeInput_jets_of_chart_vertical_exists {K : ℝ} (cap : 0 ≤ K) (N q : ℕ) :
    ∃ floor : ℝ,
      ∀ {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) (D : BandDetermination P)
        (u J M : ℝ) (p : ℕ) (fraction : Fin m → ℝ),
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, max 1 floor ≤ P.referenceLog l u) →
        let L := fun i => initialVerticalLog D i u
        let U := fun i => initialVerticalSegment P i u
        (∀ a : Fin k, let i := F.freeNode a
          VJ N (K * (P.referenceLog i u) ^ q) (L i) (U i)) →
        (∀ a : Fin k, let i := F.freeNode a
          ∀ w ∈ U i, (L i w).re ≤ P.referenceLog i u + 1) →
        ∀ (j : Fin m) (a : Fin k) (r : ℕ) (w : ℝ), j ≤ F.freeNode a → r ≤ N → w ∈ U j →
          ‖realJet r (fun v => Complex.exp (P.freeLog ((v : ℂ) + Complex.I * w) a)) u‖ ≤
            Real.exp (3 * P.referenceLog (F.freeNode a) u) := by
  obtain ⟨floor, bound⟩ := initialFreeJets_of_vertical_log_exists K cap q N
  refine ⟨floor, ?_⟩
  intro m k F P D u J M p fraction column floors L U jets real j a r w ordered order hw
  let i := F.freeNode a
  let z := (u : ℂ) + Complex.I * w
  have one : 1 ≤ P.referenceLog i u := (le_max_left _ _).trans (floors i)
  have inSlice : w ∈ U i := column.nested (zero_lt_one.trans_le one) ordered hw
  have mem := column.inside i w inSlice
  have zRe : z.re = u := by simp [z]
  have zIm : z.im = w := by simp [z]
  have same : EqOn (fun v : ℝ => P.freeLog ((u : ℂ) + Complex.I * v) a) (L i) (U i) :=
    fun v hv => (D.free_identity _ (column.inside i v hv).1 a).symm
  have openU : IsOpen (U i) := isOpen_Ioo
  have freeJets := VJ.congr openU same (jets a)
  have estimate := bound P a z mem.2
  rw [zRe, zIm] at estimate
  refine estimate ((le_max_right _ _).trans (floors i)) ?_ ?_ r order
  · rw [← D.free_identity z mem.1 a]
    exact real a w inSlice
  · intro l positive finite
    rw [realJet_eq_iteratedDeriv]
    exact freeJets w inSlice l positive finite

#print axioms initialFreeInput_jets_of_chart_vertical_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
