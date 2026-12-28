import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed numerical row and its ambient germ

A numerical row has a unique analytic model on independent
passive ordinary variables. The same models represent the actual
row along every retested regime. Source:
`04-calculus.tex:1121–1133,05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace FloorPlan

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} (R : FloorPlan I)

set_option backward.isDefEq.respectTransparency false in
/-- The selected numerical chart is open in all ordinary
coordinates. Two analytic models of the row therefore agree as
germs on the independent passive block. -/
theorem numerical_row_germ_unique (i : Fin R.extension.scaleCount)
    {f g : Space (R.extension.ordinaryCount-I.n) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (left : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = f (additions R.extension u))
    (right : ∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
      R.extension.flag.backgroundValue i (Fin.append u z) = g (additions R.extension u)) :
    f =ᶠ[𝓝 0] g := by
  let S := R.extension
  have fn : AnalyticAt ℝ (f ∘ additions S) S.flag.ordinaryLimit :=
    (show AnalyticAt ℝ f (additions S S.flag.ordinaryLimit) by rw [R.additions_zero]; exact hf).comp
      ((additions S).analyticAt _)
  have gn : AnalyticAt ℝ (g ∘ additions S) S.flag.ordinaryLimit :=
    (show AnalyticAt ℝ g (additions S S.flag.ordinaryLimit) by rw [R.additions_zero]; exact hg).comp
      ((additions S).analyticAt _)
  have germ : f ∘ additions S =ᶠ[𝓝 S.flag.ordinaryLimit] g ∘ additions S := by
    apply germ_of_flag S.flag fn gn
    filter_upwards [left,right] with u hu hv z inside
    exact (hu z inside).symm.trans (hv z inside)
  let embed (u : Space (S.ordinaryCount-I.n)) : Space S.ordinaryCount :=
    fun j => if h : j.val < S.ordinaryCount-I.n then u ⟨j.val,h⟩ else S.flag.ordinaryLimit j
  have cont : Continuous embed := by
    apply continuous_pi
    intro j
    by_cases h : j.val < S.ordinaryCount-I.n
    · simpa only [embed,dite_eq_left h] using (continuous_apply (⟨j.val,h⟩ : Fin (S.ordinaryCount-I.n)) :
        Continuous (fun u : Space (S.ordinaryCount-I.n) => u ⟨j.val,h⟩))
    · simpa only [embed,dite_eq_right h] using
        (continuous_const : Continuous (fun _ : Space (S.ordinaryCount-I.n) => S.flag.ordinaryLimit j))
  have base : embed 0 = S.flag.ordinaryLimit := by
    funext j
    by_cases h : j.val < S.ordinaryCount-I.n
    · simp only [embed,dite_eq_left h,Pi.zero_apply]
      have zero := congrFun R.additions_zero ⟨j.val,h⟩
      change S.flag.ordinaryLimit (Fin.castLE (Nat.sub_le S.ordinaryCount I.n) ⟨j.val,h⟩) = 0 at zero
      have read : Fin.castLE (Nat.sub_le S.ordinaryCount I.n) ⟨j.val,h⟩ = j := Fin.ext rfl
      rw [read] at zero
      exact zero.symm
    · simp only [embed,dite_eq_right h]
  have inverse (u : Space (S.ordinaryCount-I.n)) : additions S (embed u) = u := by
    funext j
    rw [additions_apply]
    change (if h : (Fin.castLE (Nat.sub_le S.ordinaryCount I.n) j).val < S.ordinaryCount-I.n then
      u ⟨_,h⟩ else S.flag.ordinaryLimit _) = _
    rw [dite_eq_left (by exact j.isLt)]
    rfl
  have close : Tendsto embed (𝓝 0) (𝓝 S.flag.ordinaryLimit) := base ▸ cont.tendsto 0
  filter_upwards [germ.comp_tendsto close] with u hu
  change f (additions S (embed u)) = g (additions S (embed u)) at hu
  rwa [inverse] at hu

end FloorPlan

/-- On a centered ordinary chart, eventual equality of the
passive analytic models transports the actual all-regime row. -/
theorem EndRow.congr_germ
    {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {H : Endpoint source} {e i : ℕ} {f g : Space e → ℝ} (row : EndRow H e f i)
    (center : H.b = 0) (same : f =ᶠ[𝓝 0] g) : EndRow H e g i := by
  intro l hl dep
  obtain ⟨size,read⟩ := row l hl dep
  refine ⟨size,fun W => ?_⟩
  have limit : Tendsto (fun (a : ℕ) (j : Fin e) => W.point a (Fin.castAdd H.k (Fin.castLE size j))) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have read := tendsto_pi_nhds.mp W.ordinary_converges (Fin.castLE size j)
    have eq : H.b (Fin.castLE size j) = (0 : Space e) j := by
      exact congrFun center (Fin.castLE size j)
    exact eq ▸ read
  filter_upwards [read W,limit.eventually same] with a ha hb
  exact ha.trans hb

#print axioms FloorPlan.numerical_row_germ_unique
#print axioms EndRow.congr_germ

end Hilbert16.CleanRoom
