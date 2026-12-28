import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The common numerical floor for a fourth-power contour setup -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Choose one real logarithm and gap floor for the contour regime, before
the paths and the starts on which the estimates are used.
Source `02-flags.tex:581–630` and `04-calculus.tex:46–57,795–812`. -/
theorem initialCommon_contourSetup_exists (m : ℕ) {C w θ : ℝ} (Cnonnegative : 0 ≤ C)
    (weight : 2 ≤ w) (θPositive : 0 < θ) (θHalf : θ ≤ 1 / 2) (p : ℕ) :
    ∃ floor : ℝ, ∀ {k : ℕ} {F : FlagSignature m k} {P : FreePath F}
      {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
      (H : PathEstimates P D N width start) (wide : 4 ≤ width) (Cbound : H.constant ≤ C)
      (pbound : H.polylogPower ≤ p) (ε : Fin m → ℝ) (angle : ∀ j, θ ≤ ε j ∧ ε j ≤ 1 / 2)
      (s : ℝ) (starts : start ≤ s),
      (∀ u, s < u → H.error.value u ≤ 1 / 100) →
      (∀ j u, s < u → floor ≤ P.referenceLog j u) →
      (∀ j l u, s < u → j < l → floor ≤ P.referenceLog j u - P.referenceLog l u) →
      ∃ S : Setup H, S.C = C ∧ S.Pw = p ∧ S.w = w ∧ S.K = 4 ∧
        S.ε = ε ∧ S.εmin = θ ∧ S.S0 = s := by
  obtain ⟨refFloor, refLarge⟩ := eventually_atTop.mp (eventually_Qf m Cnonnegative θPositive p (w := w))
  obtain ⟨gapFloor, gapLarge⟩ := eventually_atTop.mp
    (eventually_Qg m Cnonnegative (show 0 < w by linarith only [weight]) θPositive p)
  refine ⟨max refFloor gapFloor, ?_⟩
  intro k F P D N width start H wide Cbound pbound ε angle s starts errors references gaps
  let S : Setup H := {
    C := C
    Pw := p
    w := w
    K := 4
    ε := ε
    εmin := θ
    S0 := s
    hC := Cbound
    hP := pbound
    hw := wide
    hwt := weight
    hK2 := by norm_num
    hK4 := le_rfl
    hεmin := θPositive
    hεh := θHalf
    hε := fun j => ⟨(angle j).1, join_of_half θPositive θHalf (angle j).2⟩
    hS0 := starts
    regime := fun u late => {
      start_lt := starts.trans_lt late
      err := errors u late
      big := fun j => refLarge _ ((le_max_left _ _).trans (references j u late))
      gap := fun j l order => gapLarge _ ((le_max_right _ _).trans (gaps j l u late order)) } }
  exact ⟨S, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms initialCommon_contourSetup_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
