import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.JetBoundAdd
import Hilbert16.ExponentialMonomial.Pending.JetBoundConstMul
import Hilbert16.ExponentialMonomial.Pending.JetBoundMul
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# The slot derivative of a band approximation

Source: 04-calculus.tex:356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open Set Filter
open scoped Topology BigOperators Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. Fix a fringe point; read `W^a` on the chosen representative of the band logarithm and the
coefficients on chosen representatives (`repValue`). Put `P = ∑_{a<c} W^a D c_a`,
`Q = -∑_{a<c} a W^a c_a`, `r = D(g - ∑_{a<c} W^a c_a)`. Since `D W^a = -a W^a D(exp log Z) =
-a W^a X` near the point (`X = scaleSlotJet`, the same germ for every representative of the
logarithm at that lift), `D g = P + Q X + r` near the point. The jets of order `N` of `r` are
jets of order `N + 1` of the remainder at the cutoff `c` (`approx` at `c`): `r` is bounded by
`K e^{-(c-η)Y}`. `P` approximates `s'` and `Q` approximates `-(euler s)` for every cutoff
`c₀ ≤ c`: the difference is `∑_{c₀ ≤ a < c}` of the omitted terms, each at most a constant times
`e^{-(a-η-δ)Y} ≤ e^{-(c₀-η-δ)Y}` (coefficient growth at order `N + 1` bounds the jets of `D c_a`
at order `N`; weight jets lose `δ`). Representatives of the coefficients of `s'` are those of
`s` (`liftedIndependentJet` keeps the representatives); `euler` multiplies the coefficient at
`a > 0` by `a` (`TailSeries.euler`, OwningSymbols/TailSeries.lean).
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean,
with the bounds `B` and the requested words `hNW`),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/

private theorem complexIndependentJet_zero {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    have hfun : complexIndependentJet rest (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
      funext y
      exact ih y
    simp [complexIndependentJet, hfun]

private theorem jetBound_zero {d : ℕ} {x : ComplexSpace d} (N : ℕ) :
    JetBound (fun _ : ComplexSpace d => (0 : ℂ)) x N 0 := by
  intro w _
  rw [complexIndependentJet_zero, norm_zero]

private theorem JetBound.of_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} {N : ℕ} {B : ℝ} (h : f =ᶠ[nhds x] g) (hf : JetBound f x N B) :
    JetBound g x N B := by
  intro w hw
  have hjet : complexIndependentJet w f x = complexIndependentJet w g x :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq h w).self_of_nhds
  rw [← hjet]
  exact hf w hw

private theorem representative_value_eventuallyEq {d : ℕ} (g : LiftedFunction Tag d)
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    g.value r.representative =ᶠ[nhds x] g.value s.representative := by
  filter_upwards [(g.domain_open r.representative).mem_nhds r.contains,
    (g.domain_open s.representative).mem_nhds s.contains] with y hyr hys
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨hyr, hys⟩

private theorem mul_eventuallyEq {d : ℕ} {f₁ f₂ g₁ g₂ : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (hf : f₁ =ᶠ[nhds x] g₁) (hg : f₂ =ᶠ[nhds x] g₂) :
    (fun y => f₁ y * f₂ y) =ᶠ[nhds x] fun y => g₁ y * g₂ y := by
  filter_upwards [hf, hg] with y hyf hyg
  rw [hyf, hyg]

private theorem sum_fn_eventuallyEq {d : ℕ} {s : Finset ℝ} {f g : ℝ → ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : ∀ a ∈ s, f a =ᶠ[nhds x] g a) :
    (fun y => ∑ a ∈ s, f a y) =ᶠ[nhds x] (fun y => ∑ a ∈ s, g a y) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact EventuallyEq.of_eq (by funext y; simp)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem jetBound_finset_sum {d : ℕ} {α : Type} [DecidableEq α] {S : Finset α}
    {F : α → ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hF : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (F p) U) {x : ComplexSpace d} (hx : x ∈ U)
    {N : ℕ} {B : α → ℝ} (hB : ∀ p ∈ S, JetBound (F p) x N (B p)) :
    JetBound (fun y => ∑ p ∈ S, F p y) x N (∑ p ∈ S, B p) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    have : (fun y => ∑ p ∈ (∅ : Finset α), F p y) = fun _ => (0 : ℂ) := by
      funext y; simp
    rw [this]
    exact jetBound_zero _
  | insert p S hp ih =>
    rw [Finset.sum_insert hp]
    have hfun : (fun y => ∑ q ∈ insert p S, F q y) =
        fun y => F p y + ∑ q ∈ S, F q y := by
      funext y
      rw [Finset.sum_insert hp]
    rw [hfun]
    have hScont : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ q ∈ S, F q y) U :=
      ContDiffOn.sum fun q hq => hF q (Finset.mem_insert_of_mem hq)
    exact jetBound_add hU (hF p (Finset.mem_insert_self p S)) hScont hx
      (hB p (Finset.mem_insert_self p S))
      (ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))
        (fun q hq => hB q (Finset.mem_insert_of_mem hq)))

private theorem sum_split_cutoff (T : Finset ℝ) (c₀ : ℝ) (F : ℝ → ℂ) :
    ∑ a ∈ T, F a =
      ∑ a ∈ T.filter (fun a => a < c₀), F a +
        ∑ a ∈ T.filter (fun a => c₀ ≤ a), F a := by
  have : (T.filter (fun a => c₀ ≤ a)) = T.filter (fun a => ¬(a < c₀)) := by
    ext a; simp [not_lt]
  rw [this]
  exact (Finset.sum_filter_add_sum_filter_not T (fun a => a < c₀) F).symm

private theorem bandWeight_contDiffOn {sign : Bool} {t : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) t x) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ a)
      ((C.logarithm sign i i).domain ρ.representative) := by
  unfold bandWeight
  exact (((contDiffOn_const (c := -(a : ℂ))).mul
    (((C.logarithm sign i i).smooth ρ.representative).cexp)).cexp)

private theorem slot_mul (slot : ComplexDerivativeSlot (n + k))
    {f g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    {y : ComplexSpace (n + k)} (hy : y ∈ U) :
    complexIndependentJet [slot] (fun z => f z * g z) y =
      complexIndependentJet [slot] f y * g y +
        f y * complexIndependentJet [slot] g y := by
  have hdf : DifferentiableAt ℝ f y :=
    ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  have hdg : DifferentiableAt ℝ g y :=
    ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  exact complexIndependentJet_mul_cons slot [] f g y hdf hdg (fun _ => rfl)

private theorem bandWeight_slot (slot : ComplexDerivativeSlot (n + k)) {sign : Bool}
    {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ : RepresentativeAt (C.logarithm sign i i) lift x) (a : ℝ)
    {y : ComplexSpace (n + k)}
    (hy : y ∈ (C.logarithm sign i i).domain ρ.representative) :
    complexIndependentJet [slot] (bandWeight ρ a) y =
      (-(a : ℂ)) * bandWeight ρ a y *
        complexIndependentJet [slot]
          (fun y' => Complex.exp ((C.logarithm sign i i).value ρ.representative y')) y := by
  let L : ComplexSpace (n + k) → ℂ := (C.logarithm sign i i).value ρ.representative
  let Efun : ComplexSpace (n + k) → ℂ := fun z => Complex.exp (L z)
  let gfun : ComplexSpace (n + k) → ℂ := fun z => (-(a : ℂ)) * Efun z
  let Dom := (C.logarithm sign i i).domain ρ.representative
  have hDom : IsOpen Dom := (C.logarithm sign i i).domain_open ρ.representative
  have hEs : ContDiffOn ℝ (⊤ : ℕ∞) Efun Dom :=
    ((C.logarithm sign i i).smooth ρ.representative).cexp
  have hEd : DifferentiableAt ℝ Efun y :=
    ((hEs.contDiffAt (hDom.mem_nhds hy)).differentiableAt (by simp))
  have hgf : fderiv ℝ gfun y = (-(a : ℂ)) • fderiv ℝ Efun y := by
    change fderiv ℝ (fun z => (-(a : ℂ)) * Efun z) y = _
    exact fderiv_const_mul hEd (-(a : ℂ))
  have hgd : DifferentiableAt ℝ gfun y := by
    change DifferentiableAt ℝ (fun z => (-(a : ℂ)) * Efun z) y
    exact hEd.const_mul (-(a : ℂ))
  have hexp : HasFDerivAt (fun z => Complex.exp (gfun z))
      (Complex.exp (gfun y) • fderiv ℝ gfun y) y := hgd.hasFDerivAt.cexp
  have hBW : bandWeight ρ a = fun z => Complex.exp (gfun z) := by
    funext z
    unfold bandWeight
    rfl
  have hbw_y : bandWeight ρ a y = Complex.exp (gfun y) := congrFun hBW y
  rw [show complexIndependentJet [slot] (bandWeight ρ a) y =
      fderiv ℝ (bandWeight ρ a) y (Pi.single slot.1 (if slot.2 then Complex.I else 1)) from rfl,
    hBW, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [hgf]
  simp only [smul_apply, smul_eq_mul]
  have hjet : complexIndependentJet [slot] Efun y =
      fderiv ℝ Efun y (Pi.single slot.1 (if slot.2 then Complex.I else 1)) := rfl
  rw [← hjet, ← hbw_y]
  ring

private theorem slot_sum_identity (slot : ComplexDerivativeSlot (n + k))
    {α : Type} [DecidableEq α] (S : Finset α) (coeff : α → ℂ)
    (Wf Cf : α → ComplexSpace (n + k) → ℂ) (Xf : ComplexSpace (n + k) → ℂ)
    {V : Set (ComplexSpace (n + k))} (hV : IsOpen V)
    (hW : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (Wf p) V)
    (hC : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (Cf p) V)
    (hDW : ∀ p ∈ S, ∀ y ∈ V,
      complexIndependentJet [slot] (Wf p) y = coeff p * Wf p y * Xf y) :
    ∀ y ∈ V, complexIndependentJet [slot] (fun z => ∑ p ∈ S, Wf p z * Cf p z) y =
      (∑ p ∈ S, Wf p y * complexIndependentJet [slot] (Cf p) y) +
        (∑ p ∈ S, coeff p * Wf p y * Cf p y) * Xf y := by
  intro y hy
  have hdiff : ∀ p ∈ S, ∀ u z, z ∈ V →
      DifferentiableAt ℝ (complexIndependentJet u (fun w => Wf p w * Cf p w)) z := by
    intro p hp u z hz
    exact ((independentJet_smooth hV ((hW p hp).mul (hC p hp)) u).contDiffAt
      (hV.mem_nhds hz)).differentiableAt (by simp)
  rw [complexIndependentJet_finsum S (fun p z => Wf p z * Cf p z) V hV hdiff [slot] y hy]
  have hterm : ∀ p ∈ S,
      complexIndependentJet [slot] (fun z => Wf p z * Cf p z) y =
        Wf p y * complexIndependentJet [slot] (Cf p) y +
          (coeff p * Wf p y * Cf p y) * Xf y := by
    intro p hp
    rw [slot_mul slot hV (hW p hp) (hC p hp) hy, hDW p hp y hy]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_mul]

private def weightLengthFactor (len : ℕ) (c0 B0 V0 : ℝ) : ℝ :=
  (len.factorial : ℝ) *
    (max 1 ((2 : ℝ) ^ len * |c0| *
      (scaleJetConst F len * B0 * V0) ^
        ((2 * (len + 1)) ^ (m - i.val)))) ^ len

private theorem weightLengthFactor_nonneg (len : ℕ) (c0 B0 V0 : ℝ) :
    0 ≤ weightLengthFactor (F := F) (i := i) len c0 B0 V0 := by
  unfold weightLengthFactor
  positivity

private theorem weightFactor_length (word : List (ComplexDerivativeSlot (n + k)))
    (c0 B0 V0 : ℝ) :
    transitionWeightJetFactor F i word c0 B0 V0 = weightLengthFactor (F := F) (i := i) word.length c0 B0 V0 :=
  rfl

private def weightOrderFactor (N0 : ℕ) (c0 B0 V0 : ℝ) : ℝ :=
  ∑ len ∈ Finset.range (N0 + 1), weightLengthFactor (F := F) (i := i) len c0 B0 V0

private theorem weightOrderFactor_nonneg (N0 : ℕ) (c0 B0 V0 : ℝ) :
    0 ≤ weightOrderFactor (F := F) (i := i) N0 c0 B0 V0 :=
  Finset.sum_nonneg fun len _ => weightLengthFactor_nonneg len c0 B0 V0

private theorem weightFactor_le_order {N0 : ℕ} {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word.length ≤ N0) (c0 B0 V0 : ℝ) :
    transitionWeightJetFactor F i word c0 B0 V0 ≤ weightOrderFactor (F := F) (i := i) N0 c0 B0 V0 := by
  rw [weightFactor_length]
  exact Finset.single_le_sum (fun len _ => weightLengthFactor_nonneg len c0 B0 V0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))

private def lossFactor (B : DifferentiatedPacketBounds A E) (δ : ℝ) (hδ : 0 < δ) : ℝ :=
  (transitionWeightJet_family_small_loss B δ hδ).choose

private def lossVolume (m : ℕ) : ℝ := ((m : ℝ) + 1) * Real.exp 1

private def bandRoom (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ ((A.test a).geometry.room sign i).domain) : CurrentRoom C sign i :=
  (exists_band_room (E a) sign i hz).choose

private theorem bandRoom_mem (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ ((A.test a).geometry.room sign i).domain) :
    (A.test a).input z ∈ (bandRoom E a sign z hz).domain :=
  (exists_band_room (E a) sign i hz).choose_spec.1

private theorem bandRoom_lift (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ ((A.test a).geometry.room sign i).domain) :
    (bandRoom E a sign z hz).lift = (E a).lift sign i :=
  (exists_band_room (E a) sign i hz).choose_spec.2.1

private def bandRep (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) :
    RepresentativeAt (C.logarithm sign i i) ((E a).lift sign i) ((A.test a).input z) :=
  let room := bandRoom E a sign z hz.1.1
  let spec := (exists_band_room (E a) sign i hz.1.1).choose_spec
  { representative := room.logarithm i
    contains := ((room.mem_domain ((A.test a).input z)).mp spec.1).1 i
    same_lift := (room.logarithm_lift i).trans spec.2.1 }

private theorem bandWeight_bandRep (E : ∀ a, PacketEvaluation C (A.test a)) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) (t : ℝ) :
    bandWeight (bandRep E a sign z hz) t =
      fun y => Complex.exp (-(t : ℂ) * (bandRoom E a sign z hz.1.1).scaleValue i y) := by
  unfold bandWeight bandRep CurrentRoom.scaleValue
  rfl

private theorem bandWeight_eventually {sign : Bool} {lift : Tag} {x : ComplexSpace (n + k)}
    (ρ σ : RepresentativeAt (C.logarithm sign i i) lift x) (t : ℝ) :
    bandWeight ρ t =ᶠ[nhds x] bandWeight σ t := by
  have hlog := representative_value_eventuallyEq (C.logarithm sign i i) ρ σ
  have hexp : (fun y => Complex.exp ((C.logarithm sign i i).value ρ.representative y)) =ᶠ[nhds x]
      fun y => Complex.exp ((C.logarithm sign i i).value σ.representative y) :=
    hlog.mono fun y hy => congrArg Complex.exp hy
  filter_upwards [hexp] with y hy
  unfold bandWeight
  rw [hy]

private theorem bandWeight_order_bound (B : DifferentiatedPacketBounds A E) {δ : ℝ}
    (hδ : 0 < δ) {N0 : ℕ} {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hreadyB : B.threshold.Ready (A.test a).path z.re)
    (hreadyL : (transitionWeightLossThreshold A δ).Ready (A.test a).path z.re)
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N0 → w ∈ W.derivatives)
    (t : ℝ) :
    JetBound (bandWeight (bandRep E a sign z hz) t) ((A.test a).input z) N0
      (weightOrderFactor (F := F) (i := i) N0 t (lossFactor B δ hδ) (lossVolume m) *
        Real.exp (-(t - δ) *
          (((A.test a).geometry.determination sign i).scale i z).re)) := by
  intro w hw
  have hfun := bandWeight_bandRep E a sign z hz t
  have hjet : complexIndependentJet w (bandWeight (bandRep E a sign z hz) t)
      ((A.test a).input z) = transitionWeightJet (E a) sign i t w z := by
    rw [hfun]
    exact transitionWeightJet_eq_complexIndependentJet (E a) sign i t w hz.1.1
      (bandRoom E a sign z hz.1.1) (bandRoom_mem E a sign z hz.1.1) (bandRoom_lift E a sign z hz.1.1)
  have hnorm := (transitionWeightJet_family_small_loss B δ hδ).choose_spec.2 a sign i t w
    (hwords w hw) z (BandRoom.fringe_subset_belowSide ((A.test a).geometry.room sign i) hz.1)
    hreadyB hreadyL
  rw [hjet]
  have hfac : transitionWeightJetFactor F i w t (lossFactor B δ hδ) (lossVolume m) ≤
      weightOrderFactor (F := F) (i := i) N0 t (lossFactor B δ hδ) (lossVolume m) := by
    exact weightFactor_le_order hw t _ _
  calc
    ‖transitionWeightJet (E a) sign i t w z‖ ≤
        transitionWeightJetFactor F i w t (lossFactor B δ hδ) (lossVolume m) *
          Real.exp (-(t - δ) * (((A.test a).geometry.determination sign i).scale i z).re) := hnorm
    _ ≤ weightOrderFactor (F := F) (i := i) N0 t (lossFactor B δ hδ) (lossVolume m) *
          Real.exp (-(t - δ) * (((A.test a).geometry.determination sign i).scale i z).re) :=
      mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)

private theorem terms_support {s : TailSeries C D i hi} {c t : ℝ} (ht : t ∈ s.terms c) :
    t ∈ s.support ∧ t < c :=
  (TailSeries.mem_terms s c t).mp ht

private theorem term_of_lower {s : TailSeries C D i hi} {c c₀ t : ℝ}
    (hc₀ : c₀ ≤ c) (ht : t ∈ s.terms c₀) : t ∈ s.terms c := by
  have h := (TailSeries.mem_terms s c₀ t).mp ht
  exact (TailSeries.mem_terms s c t).mpr ⟨h.1, lt_of_lt_of_le h.2 hc₀⟩

private theorem terms_of_support {s₁ s₂ : TailSeries C D i hi}
    (h : s₁.support = s₂.support) (c₀ : ℝ) : s₁.terms c₀ = s₂.terms c₀ := by
  ext a
  simp only [TailSeries.mem_terms, h]

private theorem terms_filter_lt {s : TailSeries C D i hi} {c c₀ : ℝ} (hc₀ : c₀ ≤ c) :
    (s.terms c).filter (fun a => a < c₀) = s.terms c₀ := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hT, hlt⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs, _⟩ := (TailSeries.mem_terms s c a).mp hT
    exact (TailSeries.mem_terms s c₀ a).mpr ⟨hs, hlt⟩
  · intro ha
    obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms s c₀ a).mp ha
    exact Finset.mem_filter.mpr
      ⟨(TailSeries.mem_terms s c a).mpr ⟨hs, lt_of_lt_of_le hlt hc₀⟩, hlt⟩

private def coefRepGet {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) (t : ℝ)
    (ht : t ∈ s.support ∧ t < c) :
    RepresentativeAt ((s.coef t).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
      ((A.test a).input z) :=
  Classical.choice (h.reps t ht.1 ht.2 a sign z hz)

private def growthConst {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (t : ℝ) : ℝ :=
  if ht : t ∈ s.support ∧ t < c then (h.coef_growth t ht.1 ht.2).choose else 0

private def growthThreshold {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (t : ℝ) : RateThreshold m :=
  if ht : t ∈ s.support ∧ t < c then (h.coef_growth t ht.1 ht.2).choose_spec.choose else ⟨[]⟩

private theorem growth_spec {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (t : ℝ) (ht : t ∈ s.support ∧ t < c) :
    FamilyThreshold A (growthThreshold h t) ∧
      ∀ a sign z, z ∈ bandFringe A E a sign i →
        (growthThreshold h t).Ready (A.test a).path z.re →
        ∀ r : RepresentativeAt ((s.coef t).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
          ((A.test a).input z),
          JetBound (((s.coef t).fn sign).value r.representative) ((A.test a).input z) M
            (growthConst h t *
              Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re)) := by
  unfold growthThreshold growthConst
  rw [dif_pos ht, dif_pos ht]
  exact (h.coef_growth t ht.1 ht.2).choose_spec.choose_spec

private def combinedThreshold {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (B : DifferentiatedPacketBounds A E) (δ : ℝ) :
    RateThreshold m :=
  ⟨B.threshold.comparisons ++
    ((transitionWeightLossThreshold A δ).comparisons ++
      ((s.terms c).toList.map (growthThreshold h)).flatMap (fun H => H.comparisons))⟩

private theorem combinedThreshold_family {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (B : DifferentiatedPacketBounds A E) (δ : ℝ) :
    FamilyThreshold A (combinedThreshold h B δ) := by
  intro e he
  unfold combinedThreshold at he
  rcases List.mem_append.mp he with he | he
  · exact B.threshold_expressions e he
  · rcases List.mem_append.mp he with he | he
    · exact transitionWeightLossThreshold_expressions A δ e he
    · obtain ⟨H, hH, he⟩ := List.mem_flatMap.mp he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hH
      exact (growth_spec h t (terms_support (Finset.mem_toList.mp ht))).1 e he

private theorem combined_ready {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (B : DifferentiatedPacketBounds A E) (δ : ℝ)
    {a : ι} {z : ℂ}
    (hready : (combinedThreshold h B δ).Ready (A.test a).path z.re) :
    B.threshold.Ready (A.test a).path z.re ∧
      (transitionWeightLossThreshold A δ).Ready (A.test a).path z.re ∧
      ∀ t ∈ s.terms c, (growthThreshold h t).Ready (A.test a).path z.re := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hready e (by
      unfold combinedThreshold
      exact List.mem_append_left _ he)
  · intro e he
    exact hready e (by
      unfold combinedThreshold
      exact List.mem_append_right _ (List.mem_append_left _ he))
  · intro t ht e he
    exact hready e (by
      unfold combinedThreshold
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨growthThreshold h t,
          List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩, he⟩)))

private def weightTerm {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) (t : ℝ) :
    ComplexSpace (n + k) → ℂ :=
  if ht : t ∈ s.support ∧ t < c then
    fun y => bandWeight (bandRep E a sign z hz) t y *
      ((s.coef t).fn sign).value (coefRepGet h a sign z hz t ht).representative y
  else
    fun _ => 0

private def slotTerm {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (slot : ComplexDerivativeSlot (n + k)) (h : BandApprox A E g s M η c)
    (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) (t : ℝ) :
    ComplexSpace (n + k) → ℂ :=
  if ht : t ∈ s.support ∧ t < c then
    fun y => bandWeight (bandRep E a sign z hz) t y *
      complexIndependentJet [slot]
        (((s.coef t).fn sign).value (coefRepGet h a sign z hz t ht).representative) y
  else
    fun _ => 0

private def eulerTerm {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) (a : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ bandFringe A E a sign i) (t : ℝ) :
    ComplexSpace (n + k) → ℂ :=
  if ht : t ∈ s.support ∧ t < c then
    fun y => (-(t : ℂ)) * bandWeight (bandRep E a sign z hz) t y *
      ((s.coef t).fn sign).value (coefRepGet h a sign z hz t ht).representative y
  else
    fun _ => 0

private theorem weightTerm_pos {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) {t : ℝ}
    (ht : t ∈ s.support ∧ t < c) :
    weightTerm h a sign z hz t =
      fun y => bandWeight (bandRep E a sign z hz) t y *
        ((s.coef t).fn sign).value (coefRepGet h a sign z hz t ht).representative y := by
  unfold weightTerm
  rw [dif_pos ht]

private theorem slotTerm_pos {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (slot : ComplexDerivativeSlot (n + k)) (h : BandApprox A E g s M η c)
    {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) {t : ℝ}
    (ht : t ∈ s.support ∧ t < c) :
    slotTerm slot h a sign z hz t =
      fun y => bandWeight (bandRep E a sign z hz) t y *
        complexIndependentJet [slot]
          (((s.coef t).fn sign).value
            (coefRepGet h a sign z hz t ht).representative) y := by
  unfold slotTerm
  rw [dif_pos ht]

private theorem eulerTerm_pos {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) {t : ℝ}
    (ht : t ∈ s.support ∧ t < c) :
    eulerTerm h a sign z hz t =
      fun y => (-(t : ℂ)) * bandWeight (bandRep E a sign z hz) t y *
        ((s.coef t).fn sign).value (coefRepGet h a sign z hz t ht).representative y := by
  unfold eulerTerm
  rw [dif_pos ht]

private theorem eulerTerm_zero {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {M : ℕ} {η c : ℝ}
    (h : BandApprox A E g s M η c) {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) {t : ℝ} (ht0 : t = 0) :
    eulerTerm h a sign z hz t = fun _ => (0 : ℂ) := by
  subst ht0
  unfold eulerTerm
  split_ifs with ht
  · funext y
    simp
  · rfl

private theorem derivJet_bound {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ}
    (h : BandApprox A E g s (N + 1) η c) (slot : ComplexDerivativeSlot (n + k))
    {t : ℝ} (ht : t ∈ s.support ∧ t < c) {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hready : (growthThreshold h t).Ready (A.test a).path z.re)
    (r : RepresentativeAt ((s.coef t).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
      ((A.test a).input z)) :
    JetBound (complexIndependentJet [slot] (((s.coef t).fn sign).value r.representative))
      ((A.test a).input z) N
      (growthConst h t *
        Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re)) := by
  intro w hw
  have happ := congrFun (independentJet_append w [slot]
    (((s.coef t).fn sign).value r.representative)) ((A.test a).input z)
  rw [happ]
  exact (growth_spec h t ht).2 a sign z hz hready r (w ++ [slot]) (by
    simp only [List.length_append, List.length_singleton]
    omega)

private theorem valueJet_bound {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ}
    (h : BandApprox A E g s (N + 1) η c) {t : ℝ} (ht : t ∈ s.support ∧ t < c)
    {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hready : (growthThreshold h t).Ready (A.test a).path z.re)
    (r : RepresentativeAt ((s.coef t).fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
      ((A.test a).input z)) :
    JetBound (((s.coef t).fn sign).value r.representative) ((A.test a).input z) N
      (growthConst h t *
        Real.exp (η * (((A.test a).geometry.determination sign i).scale i z).re)) :=
  ((growth_spec h t ht).2 a sign z hz hready r).of_le (Nat.le_succ N)

private theorem exp_cutoff_le {t c₀ Y η₀ δ₀ : ℝ} (ht : c₀ ≤ t) (hY : 0 ≤ Y) :
    Real.exp (-(t - η₀ - δ₀) * Y) ≤ Real.exp (-(c₀ - (η₀ + δ₀)) * Y) := by
  apply Real.exp_le_exp.mpr
  have hdiff : c₀ - (η₀ + δ₀) ≤ t - η₀ - δ₀ := by linarith
  have hmul := mul_le_mul_of_nonneg_right hdiff hY
  linarith

private theorem slotTerm_jetBound (slot : ComplexDerivativeSlot (n + k))
    (B : DifferentiatedPacketBounds A E) {δ η c : ℝ} {N : ℕ}
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {s : TailSeries C D i hi}
    (h : BandApprox A E g s (N + 1) η c) (hδ : 0 < δ) {c₀ t : ℝ} (htc : c₀ ≤ t)
    {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hreadyB : B.threshold.Ready (A.test a).path z.re)
    (hreadyL : (transitionWeightLossThreshold A δ).Ready (A.test a).path z.re)
    (hreadyG : (growthThreshold h t).Ready (A.test a).path z.re)
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (ht : t ∈ s.support ∧ t < c) :
    JetBound (slotTerm slot h a sign z hz t) ((A.test a).input z) N
      ((2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
          growthConst h t *
        Real.exp (-(c₀ - (η + δ)) *
          (((A.test a).geometry.determination sign i).scale i z).re)) := by
  let x0 := (A.test a).input z
  let Y := (((A.test a).geometry.determination sign i).scale i z).re
  let ρ := bandRep E a sign z hz
  let r0 := coefRepGet h a sign z hz t ht
  let U := (C.logarithm sign i i).domain ρ.representative ∩
    ((s.coef t).fn sign).domain r0.representative
  have hU : IsOpen U :=
    ((C.logarithm sign i i).domain_open ρ.representative).inter
      (((s.coef t).fn sign).domain_open r0.representative)
  have hxU : x0 ∈ U := ⟨ρ.contains, r0.contains⟩
  have hpos := slotTerm_pos slot h hz ht
  rw [hpos]
  have hY : 0 < Y := (A.test a).geometry.scale_re_positive (j := i) (i := i) le_rfl hz.1.1
  have hW := bandWeight_order_bound B hδ hz hreadyB hreadyL hwords t
  have hC := derivJet_bound h slot ht hz hreadyG r0
  have hG0 : 0 ≤ growthConst h t :=
    nonneg_of_mul_nonneg_left (hC.nonneg) (Real.exp_pos _)
  have hWm : ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ t) U :=
    (bandWeight_contDiffOn ρ t).mono fun _ hy => hy.1
  have hCm : ContDiffOn ℝ (⊤ : ℕ∞)
      (complexIndependentJet [slot] (((s.coef t).fn sign).value r0.representative)) U :=
    (independentJet_smooth (((s.coef t).fn sign).domain_open r0.representative)
      (((s.coef t).fn sign).smooth r0.representative) [slot]).mono fun _ hy => hy.2
  have hmul := jetBound_mul hU hWm hCm hxU hW hC
  have hpref : 0 ≤ (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
      growthConst h t :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (weightOrderFactor_nonneg (F := F) (i := i) _ _ _ _)) hG0
  have hAlg : (2 : ℝ) ^ N *
      (weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * Real.exp (-(t - δ) * Y)) *
      (growthConst h t * Real.exp (η * Y)) =
      (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t *
        Real.exp (-(t - η - δ) * Y) := by
    have hE : Real.exp (-(t - δ) * Y) * Real.exp (η * Y) = Real.exp (-(t - η - δ) * Y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t *
            (Real.exp (-(t - δ) * Y) * Real.exp (η * Y)) := by ring
      _ = _ := by rw [hE]
  have hcut : Real.exp (-(t - η - δ) * Y) ≤ Real.exp (-(c₀ - (η + δ)) * Y) :=
    exp_cutoff_le (η₀ := η) (δ₀ := δ) htc hY.le
  apply hmul.mono
  calc
    (2 : ℝ) ^ N *
        (weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * Real.exp (-(t - δ) * Y)) *
        (growthConst h t * Real.exp (η * Y)) =
        (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
          growthConst h t * Real.exp (-(t - η - δ) * Y) := hAlg
    _ ≤ (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
          growthConst h t * Real.exp (-(c₀ - (η + δ)) * Y) :=
      mul_le_mul_of_nonneg_left hcut hpref

private theorem eulerTerm_jetBound (B : DifferentiatedPacketBounds A E) {δ η c : ℝ} {N : ℕ}
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {s : TailSeries C D i hi}
    (h : BandApprox A E g s (N + 1) η c) (hδ : 0 < δ) {c₀ t : ℝ} (htc : c₀ ≤ t)
    {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i)
    (hreadyB : B.threshold.Ready (A.test a).path z.re)
    (hreadyL : (transitionWeightLossThreshold A δ).Ready (A.test a).path z.re)
    (hreadyG : (growthThreshold h t).Ready (A.test a).path z.re)
    (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (ht : t ∈ s.support ∧ t < c) :
    JetBound (eulerTerm h a sign z hz t) ((A.test a).input z) N
      (‖(-(t : ℂ))‖ *
          ((2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
            growthConst h t) *
        Real.exp (-(c₀ - (η + δ)) *
          (((A.test a).geometry.determination sign i).scale i z).re)) := by
  let x0 := (A.test a).input z
  let Y := (((A.test a).geometry.determination sign i).scale i z).re
  let ρ := bandRep E a sign z hz
  let r0 := coefRepGet h a sign z hz t ht
  let U := (C.logarithm sign i i).domain ρ.representative ∩
    ((s.coef t).fn sign).domain r0.representative
  have hU : IsOpen U :=
    ((C.logarithm sign i i).domain_open ρ.representative).inter
      (((s.coef t).fn sign).domain_open r0.representative)
  have hxU : x0 ∈ U := ⟨ρ.contains, r0.contains⟩
  have hpos := eulerTerm_pos h hz ht
  rw [hpos]
  have hfun : (fun y => (-(t : ℂ)) * bandWeight ρ t y *
      ((s.coef t).fn sign).value r0.representative y) =
      fun y => (-(t : ℂ)) * (bandWeight ρ t y *
        ((s.coef t).fn sign).value r0.representative y) := by
    funext y; ring
  rw [hfun]
  have hY : 0 < Y := (A.test a).geometry.scale_re_positive (j := i) (i := i) le_rfl hz.1.1
  have hW := bandWeight_order_bound B hδ hz hreadyB hreadyL hwords t
  have hC := valueJet_bound h ht hz hreadyG r0
  have hG0 : 0 ≤ growthConst h t :=
    nonneg_of_mul_nonneg_left hC.nonneg (Real.exp_pos _)
  have hWm : ContDiffOn ℝ (⊤ : ℕ∞) (bandWeight ρ t) U :=
    (bandWeight_contDiffOn ρ t).mono fun _ hy => hy.1
  have hCm : ContDiffOn ℝ (⊤ : ℕ∞) (((s.coef t).fn sign).value r0.representative) U :=
    (((s.coef t).fn sign).smooth r0.representative).mono fun _ hy => hy.2
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => bandWeight ρ t y * ((s.coef t).fn sign).value r0.representative y) U :=
    hWm.mul hCm
  have hmul := jetBound_mul hU hWm hCm hxU hW hC
  have hconst := jetBound_const_mul hU hprod hxU (-(t : ℂ)) hmul
  have hinner : 0 ≤ (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
      growthConst h t :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (weightOrderFactor_nonneg (F := F) (i := i) _ _ _ _)) hG0
  have hpref : 0 ≤ ‖(-(t : ℂ))‖ *
      ((2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t) :=
    mul_nonneg (norm_nonneg _) hinner
  have hAlg : ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
      (weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * Real.exp (-(t - δ) * Y)) *
      (growthConst h t * Real.exp (η * Y))) =
      ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
        weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t) *
        Real.exp (-(t - η - δ) * Y) := by
    have hE : Real.exp (-(t - δ) * Y) * Real.exp (η * Y) = Real.exp (-(t - η - δ) * Y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
            weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t) *
            (Real.exp (-(t - δ) * Y) * Real.exp (η * Y)) := by ring
      _ = _ := by rw [hE]
  have hcut : Real.exp (-(t - η - δ) * Y) ≤ Real.exp (-(c₀ - (η + δ)) * Y) :=
    exp_cutoff_le (η₀ := η) (δ₀ := δ) htc hY.le
  apply hconst.mono
  calc
    ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
        (weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * Real.exp (-(t - δ) * Y)) *
        (growthConst h t * Real.exp (η * Y))) =
        ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
          weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t) *
          Real.exp (-(t - η - δ) * Y) := hAlg
    _ ≤ ‖(-(t : ℂ))‖ * ((2 : ℝ) ^ N *
          weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t) *
          Real.exp (-(c₀ - (η + δ)) * Y) :=
      mul_le_mul_of_nonneg_left hcut hpref

private theorem euler_coef_fn (s : TailSeries C D i hi) {a : ℝ}
    (ha : a ∈ s.support \ {0}) (sign : Bool) :
    ((s.euler).coef a).fn sign =
      liftedMul (liftedConstant Tag (n + k) (a : ℂ)) ((s.coef a).fn sign) := by
  classical
  simp only [TailSeries.euler, dite_eq_left ha, CoefTail.cast_fn]
  rfl

private theorem euler_scale_coef_fn (s : TailSeries C D i hi) {a : ℝ}
    (ha : a ∈ s.support \ {0}) (sign : Bool) :
    (((s.euler).scale (-1)).coef a).fn sign =
      liftedMul (liftedConstant Tag (n + k) (-1))
        (liftedMul (liftedConstant Tag (n + k) (a : ℂ)) ((s.coef a).fn sign)) := by
  classical
  have hsup : a ∈ (s.euler).support := ha
  simp only [TailSeries.scale, dite_eq_left hsup, CoefTail.cast_fn]
  change liftedMul (liftedConstant Tag (n + k) (-1)) ((s.euler.coef a).fn sign) = _
  rw [euler_coef_fn s ha sign]

private theorem euler_scale_rep_factor (s : TailSeries C D i hi) {a : ℝ}
    (ha : a ∈ s.support \ {0}) (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt ((((s.euler).scale (-1)).coef a).fn sign) t x) :
    ∃ r₀ : RepresentativeAt ((s.coef a).fn sign) t x,
      ((((s.euler).scale (-1)).coef a).fn sign).value r.representative =
        fun y => (-(a : ℂ)) * ((s.coef a).fn sign).value r₀.representative y := by
  have hfn := euler_scale_coef_fn s ha sign
  revert r
  rw [hfn]
  intro r
  refine ⟨⟨r.representative.repG.repG, r.contains.2.2,
      r.representative.repG.coherentG.trans (r.representative.coherentG.trans r.same_lift)⟩, ?_⟩
  funext y
  change (-1) * ((a : ℂ) * ((s.coef a).fn sign).value r.representative.repG.repG y) =
    (-(a : ℂ)) * ((s.coef a).fn sign).value r.representative.repG.repG y
  ring

private theorem euler_scale_rep_of_orig (s : TailSeries C D i hi) {a : ℝ}
    (ha : a ∈ s.support \ {0}) (sign : Bool) (t : Tag) (x : ComplexSpace (n + k))
    (r₀ : RepresentativeAt ((s.coef a).fn sign) t x) :
    Nonempty (RepresentativeAt ((((s.euler).scale (-1)).coef a).fn sign) t x) := by
  have hfn := euler_scale_coef_fn s ha sign
  rw [hfn]
  exact ⟨{
    representative := {
      lift := t
      repF := t
      repG := {
        lift := t
        repF := t
        repG := r₀.representative
        coherentF := rfl
        coherentG := r₀.same_lift }
      coherentF := rfl
      coherentG := rfl }
    contains := ⟨Set.mem_univ x, ⟨Set.mem_univ x, r₀.contains⟩⟩
    same_lift := rfl }⟩

private theorem euler_scale_terms (s : TailSeries C D i hi) {c c₀ : ℝ} (hc₀ : c₀ ≤ c) :
    ((s.euler).scale (-1)).terms c₀ =
      (s.terms c).filter (fun a => a < c₀ ∧ a ≠ 0) := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hs, hlt⟩ := (TailSeries.mem_terms _ c₀ a).mp ha
    have hsup : ((s.euler).scale (-1)).support = s.support \ {0} := rfl
    rw [hsup] at hs
    obtain ⟨hsu, hne⟩ := hs
    exact Finset.mem_filter.mpr
      ⟨(TailSeries.mem_terms s c a).mpr ⟨hsu, lt_of_lt_of_le hlt hc₀⟩, hlt, hne⟩
  · intro ha
    obtain ⟨hT, hlt, hne⟩ := Finset.mem_filter.mp ha
    obtain ⟨hsu, _⟩ := (TailSeries.mem_terms s c a).mp hT
    have hsup : ((s.euler).scale (-1)).support = s.support \ {0} := rfl
    exact (TailSeries.mem_terms _ c₀ a).mpr ⟨by rw [hsup]; exact ⟨hsu, hne⟩, hlt⟩

private theorem slotCoef_eventually (slot : ComplexDerivativeSlot (n + k))
    {s s' : TailSeries C D i hi} {t : ℝ} (ht : t ∈ s.support)
    (hcoef : ∀ a ∈ s.support, ∀ sign,
      (s'.coef a).fn sign = liftedIndependentJet ((s.coef a).fn sign) [slot])
    (sign : Bool) {lift : Tag} {x : ComplexSpace (n + k)}
    (r₁ : RepresentativeAt ((s.coef t).fn sign) lift x)
    (r₂ : RepresentativeAt ((s'.coef t).fn sign) lift x) :
    complexIndependentJet [slot] (((s.coef t).fn sign).value r₁.representative) =ᶠ[nhds x]
      ((s'.coef t).fn sign).value r₂.representative := by
  have hfn := hcoef t ht sign
  revert r₂
  rw [hfn]
  intro r₂
  let r₂' : RepresentativeAt ((s.coef t).fn sign) lift x :=
    ⟨r₂.representative, r₂.contains, r₂.same_lift⟩
  have hval : (liftedIndependentJet ((s.coef t).fn sign) [slot]).value r₂.representative =
      complexIndependentJet [slot] (((s.coef t).fn sign).value r₂.representative) := rfl
  rw [hval]
  exact Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
    (representative_value_eventuallyEq ((s.coef t).fn sign) r₁ r₂') [slot]

private theorem pointwise_slot_identity (slot : ComplexDerivativeSlot (n + k))
    {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {s : TailSeries C D i hi}
    {M : ℕ} {η c : ℝ} (h : BandApprox A E g s M η c) {a : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ bandFringe A E a sign i) :
    ∀ᶠ y in nhds ((A.test a).input z),
      complexIndependentJet [slot] (g a sign z) y =
        (∑ t ∈ (s.terms c).attach, slotTerm slot h a sign z hz t.1 y) +
          (∑ t ∈ (s.terms c).attach, eulerTerm h a sign z hz t.1 y) *
            scaleSlotJet C sign i ((E a).lift sign i) ((A.test a).input z) slot y +
          complexIndependentJet [slot] (fun y => g a sign z y -
            ∑ t ∈ (s.terms c).attach, weightTerm h a sign z hz t.1 y) y := by
  classical
  obtain ⟨U0, hU0, hxU, hg⟩ := h.smooth a sign z hz
  let x0 : ComplexSpace (n + k) := (A.test a).input z
  let ρ := bandRep E a sign z hz
  let S := (s.terms c).attach
  let rep (p : {x // x ∈ s.terms c}) :=
    coefRepGet h a sign z hz p.1 (terms_support p.2)
  let Wf (p : {x // x ∈ s.terms c}) : ComplexSpace (n + k) → ℂ := bandWeight ρ p.1
  let Cf (p : {x // x ∈ s.terms c}) : ComplexSpace (n + k) → ℂ :=
    ((s.coef p.1).fn sign).value (rep p).representative
  let Xf : ComplexSpace (n + k) → ℂ := complexIndependentJet [slot]
    (fun y => Complex.exp ((C.logarithm sign i i).value ρ.representative y))
  let logD := (C.logarithm sign i i).domain ρ.representative
  let inter := ⋂ p ∈ S, ((s.coef p.1).fn sign).domain (rep p).representative
  let V := U0 ∩ logD ∩ inter
  have hV : IsOpen V :=
    ((hU0.inter ((C.logarithm sign i i).domain_open ρ.representative)).inter
      (isOpen_biInter_finset fun p _ => ((s.coef p.1).fn sign).domain_open (rep p).representative))
  have hxV : x0 ∈ V := by
    refine ⟨⟨hxU, ρ.contains⟩, ?_⟩
    exact Set.mem_iInter₂.mpr fun p _ => (rep p).contains
  have hWcont : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (Wf p) V := by
    intro p _
    exact (bandWeight_contDiffOn ρ p.1).mono fun _ hy => hy.1.2
  have hCcont : ∀ p ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (Cf p) V := by
    intro p hp
    exact (((s.coef p.1).fn sign).smooth (rep p).representative).mono fun y hy =>
      Set.mem_iInter₂.mp hy.2 p hp
  have hDW : ∀ p ∈ S, ∀ y ∈ V,
      complexIndependentJet [slot] (Wf p) y = (-(p.1 : ℂ)) * Wf p y * Xf y := by
    intro p _ y hy
    exact bandWeight_slot slot ρ p.1 hy.1.2
  have hSjet := slot_sum_identity slot S (fun p => -(p.1 : ℂ)) Wf Cf Xf hV hWcont hCcont hDW
  let Sfun := fun y => ∑ p ∈ S, Wf p y * Cf p y
  let Pfun := fun y => ∑ p ∈ S, Wf p y * complexIndependentJet [slot] (Cf p) y
  let Qfun := fun y => ∑ p ∈ S, (-(p.1 : ℂ)) * Wf p y * Cf p y
  let Rem := fun y => g a sign z y - Sfun y
  have hScont : ContDiffOn ℝ (⊤ : ℕ∞) Sfun V :=
    ContDiffOn.sum fun p hp => (hWcont p hp).mul (hCcont p hp)
  have hRcont : ContDiffOn ℝ (⊤ : ℕ∞) Rem V :=
    (hg.mono fun _ hy => hy.1.1).sub hScont
  have hgS : g a sign z = fun y => Sfun y + Rem y := by
    funext y
    simp only [Rem, Sfun]
    ring
  have hweight : Sfun = fun y => ∑ p ∈ S, weightTerm h a sign z hz p.1 y := by
    funext y
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (congrFun (weightTerm_pos h hz (terms_support p.2)) y).symm
  have hslot : Pfun = fun y => ∑ p ∈ S, slotTerm slot h a sign z hz p.1 y := by
    funext y
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (congrFun (slotTerm_pos slot h hz (terms_support p.2)) y).symm
  have heuler : Qfun = fun y => ∑ p ∈ S, eulerTerm h a sign z hz p.1 y := by
    funext y
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (congrFun (eulerTerm_pos h hz (terms_support p.2)) y).symm
  have hpoint : ∀ y ∈ V, complexIndependentJet [slot] (g a sign z) y =
      Pfun y + Qfun y * Xf y + complexIndependentJet [slot] Rem y := by
    intro y hy
    have hsum := hSjet y hy
    rw [hgS, independentJet_add hV hScont hRcont [slot] hy]
    have hsum' : complexIndependentJet [slot] Sfun y = Pfun y + Qfun y * Xf y := by
      simpa [Sfun, Pfun, Qfun] using hsum
    rw [hsum']
  have hne : Nonempty (RepresentativeAt (C.logarithm sign i i) ((E a).lift sign i) x0) := ⟨ρ⟩
  have hrv : repValue (C.logarithm sign i i) ((E a).lift sign i) x0 =
      (C.logarithm sign i i).value hne.some.representative := by
    unfold repValue
    rw [dif_pos hne]
  have hgerm := representative_value_eventuallyEq (C.logarithm sign i i) hne.some ρ
  have hexp : (fun y => Complex.exp
      ((C.logarithm sign i i).value hne.some.representative y)) =ᶠ[nhds x0]
      fun y => Complex.exp ((C.logarithm sign i i).value ρ.representative y) :=
    hgerm.mono fun y hy => congrArg Complex.exp hy
  have hjetX := Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hexp [slot]
  have hscale : scaleSlotJet C sign i ((E a).lift sign i) x0 slot =
      complexIndependentJet [slot] (fun y => Complex.exp
        ((C.logarithm sign i i).value hne.some.representative y)) := by
    funext y
    unfold scaleSlotJet
    rw [hrv]
  have hXeq : Xf =ᶠ[nhds x0] scaleSlotJet C sign i ((E a).lift sign i) x0 slot := by
    have hfun := hjetX.symm
    simpa [Xf, ← hscale] using hfun
  filter_upwards [hV.mem_nhds hxV, hXeq] with y hy hXy
  have hRem : Rem = fun y => g a sign z y - ∑ t ∈ (s.terms c).attach, weightTerm h a sign z hz t.1 y := by
    dsimp only [Rem]
    rw [hweight]
  rw [hpoint y hy, hRem, hslot, heuler, hXy]

private theorem sum_split_three (T : Finset ℝ) (c₀ : ℝ) (F : ℝ → ℂ) :
    ∑ a ∈ T, F a =
      ∑ a ∈ T.filter (fun a => a < c₀ ∧ a ≠ 0), F a +
        (∑ a ∈ T.filter (fun a => a < c₀ ∧ a = 0), F a +
          ∑ a ∈ T.filter (fun a => c₀ ≤ a), F a) := by
  rw [sum_split_cutoff T c₀ F]
  have hsplit : ∑ a ∈ T.filter (fun a => a < c₀), F a =
      ∑ a ∈ (T.filter (fun a => a < c₀)).filter (fun a => a ≠ 0), F a +
        ∑ a ∈ (T.filter (fun a => a < c₀)).filter (fun a => ¬(a ≠ 0)), F a :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : (T.filter (fun a => a < c₀)).filter (fun a => a ≠ 0) =
      T.filter (fun a => a < c₀ ∧ a ≠ 0) := by
    ext a; simp [and_assoc]
  have h2 : (T.filter (fun a => a < c₀)).filter (fun a => ¬(a ≠ 0)) =
      T.filter (fun a => a < c₀ ∧ a = 0) := by
    ext a; simp [and_assoc]
  rw [h1, h2] at hsplit
  rw [hsplit]
  abel

/-- The slot derivative of a band approximation with one more derivative splits as the
slot derivatives of the coefficients, plus `X = D Z_{i,i}` times minus the Euler series, plus
a remainder bounded at the maximal cutoff. -/
theorem bandApprox_slot_derivative {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ}
    {s s' : TailSeries C D i hi} (slot : ComplexDerivativeSlot (n + k)) {N : ℕ} {η δ c : ℝ}
    (h : BandApprox A E g s (N + 1) η c) (B : DifferentiatedPacketBounds A E)
    (hNW : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N → w ∈ W.derivatives)
    (hη : 0 ≤ η) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hsupp : s'.support = s.support)
    (hcoef : ∀ a ∈ s.support, ∀ sign,
      (s'.coef a).fn sign = liftedIndependentJet ((s.coef a).fn sign) [slot]) :
    ∃ P Q r : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ,
      BandApprox A E P s' N (η + δ) c ∧
      BandApprox A E Q ((s.euler).scale (-1)) N (η + δ) c ∧
      FringeBound A E i r N (-(c - η)) ∧
      ∀ a sign z, z ∈ bandFringe A E a sign i →
        ∀ᶠ y in nhds ((A.test a).input z),
          complexIndependentJet [slot] (g a sign z) y = P a sign z y +
            Q a sign z y * scaleSlotJet C sign i ((E a).lift sign i) ((A.test a).input z) slot y +
              r a sign z y := by
  classical
  let P : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z =>
    if hz : z ∈ bandFringe A E a sign i then
      fun y => ∑ t ∈ (s.terms c).attach, slotTerm slot h a sign z hz t.1 y
    else
      fun _ => 0
  let Q : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z =>
    if hz : z ∈ bandFringe A E a sign i then
      fun y => ∑ t ∈ (s.terms c).attach, eulerTerm h a sign z hz t.1 y
    else
      fun _ => 0
  let r : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ := fun a sign z =>
    if hz : z ∈ bandFringe A E a sign i then
      complexIndependentJet [slot] (fun y => g a sign z y -
        ∑ t ∈ (s.terms c).attach, weightTerm h a sign z hz t.1 y)
    else
      fun _ => 0
  refine ⟨P, Q, r, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a sign z hz
      let ρ := bandRep E a sign z hz
      let S := (s.terms c).attach
      let rep (p : {x // x ∈ s.terms c}) :=
        coefRepGet h a sign z hz p.1 (terms_support p.2)
      let U := (C.logarithm sign i i).domain ρ.representative ∩
        ⋂ p ∈ S, ((s.coef p.1).fn sign).domain (rep p).representative
      have hU : IsOpen U :=
        ((C.logarithm sign i i).domain_open ρ.representative).inter
          (isOpen_biInter_finset fun p _ =>
            ((s.coef p.1).fn sign).domain_open (rep p).representative)
      have hx : (A.test a).input z ∈ U :=
        ⟨ρ.contains, Set.mem_iInter₂.mpr fun p _ => (rep p).contains⟩
      have hPeq : P a sign z = fun y => ∑ p ∈ S, slotTerm slot h a sign z hz p.1 y := by
        unfold P
        rw [dif_pos hz]
      rw [hPeq]
      refine ⟨U, hU, hx, ContDiffOn.sum ?_⟩
      intro p hp
      rw [slotTerm_pos slot h hz (terms_support p.2)]
      exact ((bandWeight_contDiffOn ρ p.1).mono fun _ hy => hy.1).mul
        ((independentJet_smooth (((s.coef p.1).fn sign).domain_open (rep p).representative)
          (((s.coef p.1).fn sign).smooth (rep p).representative) [slot]).mono fun y hy =>
            Set.mem_iInter₂.mp hy.2 p hp)
    · intro p hp hplt a sign z hz
      have hp' : p ∈ s.support := by simpa [hsupp] using hp
      obtain ⟨r0⟩ := h.reps p hp' hplt a sign z hz
      rw [hcoef p hp' sign]
      exact ⟨jetRepresentativeAt r0 [slot]⟩
    · intro p hp hplt
      have hp' : p ∈ s.support := by simpa [hsupp] using hp
      obtain ⟨G, Hθ, hFam, hG⟩ := h.coef_growth p hp' hplt
      refine ⟨max G 0, Hθ, hFam, ?_⟩
      intro a sign z hz hready rcoef
      have hfn := hcoef p hp' sign
      revert rcoef
      rw [hfn]
      intro rcoef
      let r0 : RepresentativeAt ((s.coef p).fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) :=
        ⟨rcoef.representative, rcoef.contains, rcoef.same_lift⟩
      let Y := (((A.test a).geometry.determination sign i).scale i z).re
      have hY : 0 < Y := (A.test a).geometry.scale_re_positive (j := i) (i := i) le_rfl hz.1.1
      have hnn := (hG a sign z hz hready r0).nonneg
      have hG0 : 0 ≤ G := nonneg_of_mul_nonneg_left hnn (Real.exp_pos _)
      intro w hw
      have hval : (liftedIndependentJet ((s.coef p).fn sign) [slot]).value rcoef.representative =
          complexIndependentJet [slot] (((s.coef p).fn sign).value r0.representative) := rfl
      rw [hval]
      have happ := congrFun (independentJet_append w [slot]
        (((s.coef p).fn sign).value r0.representative)) ((A.test a).input z)
      rw [happ]
      have hJB := hG a sign z hz hready r0 (w ++ [slot]) (by
        simp only [List.length_append, List.length_singleton]; omega)
      apply le_trans hJB
      have hmax : max G 0 = G := max_eq_left hG0
      rw [hmax]
      apply mul_le_mul_of_nonneg_left _ hG0
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) hY.le
    · intro c₀ hc₀
      let omitted := (s.terms c).filter (fun a => c₀ ≤ a)
      let pref (t : ℝ) : ℝ :=
        (2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) * growthConst h t
      let K : ℝ := ∑ t ∈ omitted, pref t
      let Hbig := combinedThreshold h B δ
      refine ⟨K, Hbig, combinedThreshold_family h B δ, ?_⟩
      intro a sign z hz hready ρarb rarb
      have hparts := combined_ready h B δ hready
      let x0 := (A.test a).input z
      let Y := (((A.test a).geometry.determination sign i).scale i z).re
      let lowFn : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ t ∈ (s.terms c).filter (fun a => a < c₀), slotTerm slot h a sign z hz t y
      let omitFn : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ t ∈ omitted, slotTerm slot h a sign z hz t y
      let targetPlain (t : ℝ) : ComplexSpace (n + k) → ℂ :=
        if ht : t ∈ s'.terms c₀ then
          fun y => bandWeight ρarb t y *
            ((s'.coef t).fn sign).value (rarb t ht).representative y
        else
          fun _ => 0
      let target : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ c' ∈ (s'.terms c₀).attach, bandWeight ρarb c'.1 y *
          ((s'.coef c'.1).fn sign).value (rarb c'.1 c'.2).representative y
      have hPfn : P a sign z = fun y => ∑ t ∈ s.terms c, slotTerm slot h a sign z hz t y := by
        unfold P
        rw [dif_pos hz]
        funext y
        exact Finset.sum_attach (s.terms c) (fun t => slotTerm slot h a sign z hz t y)
      have hsplit : P a sign z = fun y => lowFn y + omitFn y := by
        rw [hPfn]
        funext y
        rw [sum_split_cutoff (s.terms c) c₀ (fun t => slotTerm slot h a sign z hz t y)]
      have hlowSet : (s.terms c).filter (fun a => a < c₀) = s.terms c₀ := terms_filter_lt hc₀
      have hterms : s'.terms c₀ = s.terms c₀ := terms_of_support hsupp c₀
      have hterm : ∀ t ∈ s.terms c₀,
          slotTerm slot h a sign z hz t =ᶠ[nhds x0] targetPlain t := by
        intro t ht
        have ht' := terms_support (term_of_lower hc₀ ht)
        have hmem' : t ∈ s'.terms c₀ := by simpa [hterms] using ht
        have hTP : targetPlain t =
            fun y => bandWeight ρarb t y *
              ((s'.coef t).fn sign).value (rarb t hmem').representative y := by
          simp only [targetPlain, dif_pos hmem']
        rw [slotTerm_pos slot h hz ht', hTP]
        have hW := bandWeight_eventually ρarb (bandRep E a sign z hz) t
        have hC := slotCoef_eventually slot ((TailSeries.mem_terms s c₀ t).mp ht).1 hcoef sign
          (coefRepGet h a sign z hz t ht') (rarb t hmem')
        exact mul_eventuallyEq hW.symm hC
      have hplain : (fun y => ∑ t ∈ s.terms c₀, targetPlain t y) = target := by
        funext y
        rw [← hterms]
        rw [← Finset.sum_attach (s'.terms c₀) (fun t => targetPlain t y)]
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [targetPlain, dif_pos c'.2]
      have hlowEv : lowFn =ᶠ[nhds x0] target := by
        have hlowFun : lowFn =
            fun y => ∑ t ∈ s.terms c₀, slotTerm slot h a sign z hz t y := by
          funext y
          simp only [lowFn, hlowSet]
        rw [hlowFun]
        exact (sum_fn_eventuallyEq hterm).trans (EventuallyEq.of_eq hplain)
      have hdiff : omitFn =ᶠ[nhds x0] fun y => P a sign z y - target y := by
        have hsum : (fun y => lowFn y + omitFn y) =ᶠ[nhds x0]
            fun y => target y + omitFn y :=
          hlowEv.add (EventuallyEq.refl (nhds x0) omitFn)
        filter_upwards [hsum] with y hy
        have hPy : P a sign z y = lowFn y + omitFn y := congrFun hsplit y
        have hlowy : lowFn y = target y := add_right_cancel hy
        rw [hPy, hlowy]
        abel
      let ρ0 := bandRep E a sign z hz
      let rep (p : {x // x ∈ omitted}) : RepresentativeAt ((s.coef p.1).fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) x0 :=
        coefRepGet h a sign z hz p.1 (terms_support (Finset.mem_filter.mp p.2).1)
      let U := (C.logarithm sign i i).domain ρ0.representative ∩
        ⋂ p ∈ omitted.attach, ((s.coef p.1).fn sign).domain (rep p).representative
      have hU : IsOpen U :=
        ((C.logarithm sign i i).domain_open ρ0.representative).inter
          (isOpen_biInter_finset fun p _ =>
            ((s.coef p.1).fn sign).domain_open (rep p).representative)
      have hxU : x0 ∈ U :=
        ⟨ρ0.contains, Set.mem_iInter₂.mpr fun p _ => (rep p).contains⟩
      have hcont : ∀ t ∈ omitted, ContDiffOn ℝ (⊤ : ℕ∞)
          (slotTerm slot h a sign z hz t) U := by
        intro t ht
        have ht' := terms_support (Finset.mem_filter.mp ht).1
        rw [slotTerm_pos slot h hz ht']
        refine ((bandWeight_contDiffOn ρ0 t).mono fun _ hy => hy.1).mul ?_
        exact (independentJet_smooth
          (((s.coef t).fn sign).domain_open (rep ⟨t, ht⟩).representative)
          (((s.coef t).fn sign).smooth (rep ⟨t, ht⟩).representative) [slot]).mono
          fun _ hy => Set.mem_iInter₂.mp hy.2 ⟨t, ht⟩ (Finset.mem_attach omitted ⟨t, ht⟩)
      have hOne : ∀ t ∈ omitted, JetBound (slotTerm slot h a sign z hz t) x0 N
          (pref t * Real.exp (-(c₀ - (η + δ)) * Y)) := by
        intro t ht
        have htT := (Finset.mem_filter.mp ht).1
        have htc := (Finset.mem_filter.mp ht).2
        simpa [pref, Y] using slotTerm_jetBound slot B h hδ htc hz hparts.1 hparts.2.1
          (hparts.2.2 t htT) hNW (terms_support htT)
      have homitJB := jetBound_finset_sum hU hcont hxU hOne
      have hKexp : ∑ t ∈ omitted, pref t * Real.exp (-(c₀ - (η + δ)) * Y) =
          K * Real.exp (-(c₀ - (η + δ)) * Y) := by
        rw [Finset.sum_mul]
      exact JetBound.of_eventuallyEq hdiff (homitJB.mono (le_of_eq hKexp))
  · constructor
    · intro a sign z hz
      let ρ := bandRep E a sign z hz
      let S := (s.terms c).attach
      let rep (p : {x // x ∈ s.terms c}) :=
        coefRepGet h a sign z hz p.1 (terms_support p.2)
      let U := (C.logarithm sign i i).domain ρ.representative ∩
        ⋂ p ∈ S, ((s.coef p.1).fn sign).domain (rep p).representative
      have hU : IsOpen U :=
        ((C.logarithm sign i i).domain_open ρ.representative).inter
          (isOpen_biInter_finset fun p _ =>
            ((s.coef p.1).fn sign).domain_open (rep p).representative)
      have hx : (A.test a).input z ∈ U :=
        ⟨ρ.contains, Set.mem_iInter₂.mpr fun p _ => (rep p).contains⟩
      have hQeq : Q a sign z = fun y => ∑ p ∈ S, eulerTerm h a sign z hz p.1 y := by
        unfold Q
        rw [dif_pos hz]
      rw [hQeq]
      refine ⟨U, hU, hx, ContDiffOn.sum ?_⟩
      intro p hp
      rw [eulerTerm_pos h hz (terms_support p.2)]
      exact (((contDiffOn_const (c := -(p.1 : ℂ))).mul
          ((bandWeight_contDiffOn ρ p.1).mono fun _ hy => hy.1)).mul
        ((((s.coef p.1).fn sign).smooth (rep p).representative).mono fun y hy =>
          Set.mem_iInter₂.mp hy.2 p hp))
    · intro p hp hplt a sign z hz
      have hp0 : p ∈ s.support \ {0} := hp
      obtain ⟨hsu, hne⟩ := hp0
      obtain ⟨r0⟩ := h.reps p hsu hplt a sign z hz
      exact euler_scale_rep_of_orig s ⟨hsu, hne⟩ sign
        ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) r0
    · intro p hp hplt
      have hp0 : p ∈ s.support \ {0} := hp
      obtain ⟨hsu, hne⟩ := hp0
      obtain ⟨G, Hθ, hFam, hG⟩ := h.coef_growth p hsu hplt
      refine ⟨‖(-(p : ℂ))‖ * max G 0, Hθ, hFam, ?_⟩
      intro a sign z hz hready rcoef
      obtain ⟨r0, hval⟩ := euler_scale_rep_factor s ⟨hsu, hne⟩ sign
        ((E a).lift sign ⟨i.val + 1, hi⟩) ((A.test a).input z) rcoef
      rw [hval]
      let Y := (((A.test a).geometry.determination sign i).scale i z).re
      have hY : 0 < Y := (A.test a).geometry.scale_re_positive (j := i) (i := i) le_rfl hz.1.1
      have hJB := (hG a sign z hz hready r0).of_le (Nat.le_succ N)
      have hG0 : 0 ≤ G :=
        nonneg_of_mul_nonneg_left (hG a sign z hz hready r0).nonneg (Real.exp_pos _)
      have hconst := jetBound_const_mul
        (((s.coef p).fn sign).domain_open r0.representative)
        (((s.coef p).fn sign).smooth r0.representative)
        r0.contains (-(p : ℂ)) hJB
      apply hconst.mono
      have hmax : max G 0 = G := max_eq_left hG0
      rw [hmax]
      have hassoc : ‖(-(p : ℂ))‖ * (G * Real.exp (η * Y)) =
          ‖(-(p : ℂ))‖ * G * Real.exp (η * Y) := by ring
      rw [hassoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) hG0)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) hY.le
    · intro c₀ hc₀
      let matched := (s.terms c).filter (fun a => a < c₀ ∧ a ≠ 0)
      let zeros := (s.terms c).filter (fun a => a < c₀ ∧ a = 0)
      let omitted := (s.terms c).filter (fun a => c₀ ≤ a)
      let pref (t : ℝ) : ℝ :=
        ‖(-(t : ℂ))‖ *
          ((2 : ℝ) ^ N * weightOrderFactor (F := F) (i := i) N t (lossFactor B δ hδ) (lossVolume m) *
            growthConst h t)
      let K : ℝ := ∑ t ∈ omitted, pref t
      let Hbig := combinedThreshold h B δ
      refine ⟨K, Hbig, combinedThreshold_family h B δ, ?_⟩
      intro a sign z hz hready ρarb rarb
      have hparts := combined_ready h B δ hready
      let x0 := (A.test a).input z
      let Y := (((A.test a).geometry.determination sign i).scale i z).re
      let matchedFn : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ t ∈ matched, eulerTerm h a sign z hz t y
      let zeroFn : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ t ∈ zeros, eulerTerm h a sign z hz t y
      let omitFn : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ t ∈ omitted, eulerTerm h a sign z hz t y
      let se := (s.euler).scale (-1)
      let targetPlain (t : ℝ) : ComplexSpace (n + k) → ℂ :=
        if ht : t ∈ se.terms c₀ then
          fun y => bandWeight ρarb t y *
            ((se.coef t).fn sign).value (rarb t ht).representative y
        else
          fun _ => 0
      let target : ComplexSpace (n + k) → ℂ :=
        fun y => ∑ c' ∈ (se.terms c₀).attach, bandWeight ρarb c'.1 y *
          ((se.coef c'.1).fn sign).value (rarb c'.1 c'.2).representative y
      have hQfn : Q a sign z = fun y => ∑ t ∈ s.terms c, eulerTerm h a sign z hz t y := by
        unfold Q
        rw [dif_pos hz]
        funext y
        exact Finset.sum_attach (s.terms c) (fun t => eulerTerm h a sign z hz t y)
      have hsplit : Q a sign z = fun y => matchedFn y + (zeroFn y + omitFn y) := by
        rw [hQfn]
        funext y
        rw [sum_split_three (s.terms c) c₀ (fun t => eulerTerm h a sign z hz t y)]
      have hzero : zeroFn = fun _ => (0 : ℂ) := by
        funext y
        refine Finset.sum_eq_zero ?_
        intro t ht
        exact congrFun (eulerTerm_zero h hz (Finset.mem_filter.mp ht).2.2) y
      have hQshape : Q a sign z = fun y => matchedFn y + omitFn y := by
        funext y
        rw [congrFun hsplit y, congrFun hzero y]
        abel
      have hmatchSet : se.terms c₀ = matched := euler_scale_terms s hc₀
      have hterm : ∀ t ∈ matched,
          eulerTerm h a sign z hz t =ᶠ[nhds x0] targetPlain t := by
        intro t ht
        have htT : t ∈ s.terms c := (Finset.mem_filter.mp ht).1
        have hne : t ≠ 0 := (Finset.mem_filter.mp ht).2.2
        have ht' := terms_support htT
        have hmem' : t ∈ se.terms c₀ := by simpa [hmatchSet] using ht
        have hTP : targetPlain t =
            fun y => bandWeight ρarb t y *
              ((se.coef t).fn sign).value (rarb t hmem').representative y := by
          simp only [targetPlain, dif_pos hmem']
        rw [eulerTerm_pos h hz ht', hTP]
        obtain ⟨r0, hval⟩ := euler_scale_rep_factor s ⟨ht'.1, hne⟩ sign
          ((E a).lift sign ⟨i.val + 1, hi⟩) x0 (rarb t hmem')
        have hW := bandWeight_eventually ρarb (bandRep E a sign z hz) t
        have hC := representative_value_eventuallyEq ((s.coef t).fn sign)
          (coefRepGet h a sign z hz t ht') r0
        filter_upwards [hW, hC] with y hyW hyC
        rw [hval, hyW, hyC]
        ring
      have hplain : (fun y => ∑ t ∈ matched, targetPlain t y) = target := by
        funext y
        rw [← hmatchSet]
        rw [← Finset.sum_attach (se.terms c₀) (fun t => targetPlain t y)]
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [targetPlain, dif_pos c'.2]
      have hlowEv : matchedFn =ᶠ[nhds x0] target :=
        (sum_fn_eventuallyEq hterm).trans (EventuallyEq.of_eq hplain)
      have hdiff : omitFn =ᶠ[nhds x0] fun y => Q a sign z y - target y := by
        have hsum : (fun y => matchedFn y + omitFn y) =ᶠ[nhds x0]
            fun y => target y + omitFn y :=
          hlowEv.add (EventuallyEq.refl (nhds x0) omitFn)
        filter_upwards [hsum] with y hy
        have hQy : Q a sign z y = matchedFn y + omitFn y := congrFun hQshape y
        have hmy : matchedFn y = target y := add_right_cancel hy
        rw [hQy, hmy]
        abel
      let ρ0 := bandRep E a sign z hz
      let rep (p : {x // x ∈ omitted}) : RepresentativeAt ((s.coef p.1).fn sign)
          ((E a).lift sign ⟨i.val + 1, hi⟩) x0 :=
        coefRepGet h a sign z hz p.1 (terms_support (Finset.mem_filter.mp p.2).1)
      let U := (C.logarithm sign i i).domain ρ0.representative ∩
        ⋂ p ∈ omitted.attach, ((s.coef p.1).fn sign).domain (rep p).representative
      have hU : IsOpen U :=
        ((C.logarithm sign i i).domain_open ρ0.representative).inter
          (isOpen_biInter_finset fun p _ =>
            ((s.coef p.1).fn sign).domain_open (rep p).representative)
      have hxU : x0 ∈ U :=
        ⟨ρ0.contains, Set.mem_iInter₂.mpr fun p _ => (rep p).contains⟩
      have hcont : ∀ t ∈ omitted, ContDiffOn ℝ (⊤ : ℕ∞)
          (eulerTerm h a sign z hz t) U := by
        intro t ht
        have ht' := terms_support (Finset.mem_filter.mp ht).1
        rw [eulerTerm_pos h hz ht']
        exact (((contDiffOn_const (c := -(t : ℂ))).mul
            ((bandWeight_contDiffOn ρ0 t).mono fun _ hy => hy.1)).mul
          ((((s.coef t).fn sign).smooth (rep ⟨t, ht⟩).representative).mono fun _ hy =>
            Set.mem_iInter₂.mp hy.2 ⟨t, ht⟩ (Finset.mem_attach omitted ⟨t, ht⟩)))
      have hOne : ∀ t ∈ omitted, JetBound (eulerTerm h a sign z hz t) x0 N
          (pref t * Real.exp (-(c₀ - (η + δ)) * Y)) := by
        intro t ht
        have htT := (Finset.mem_filter.mp ht).1
        have htc := (Finset.mem_filter.mp ht).2
        simpa [pref, Y] using eulerTerm_jetBound B h hδ htc hz hparts.1 hparts.2.1
          (hparts.2.2 t htT) hNW (terms_support htT)
      have homitJB := jetBound_finset_sum hU hcont hxU hOne
      have hKexp : ∑ t ∈ omitted, pref t * Real.exp (-(c₀ - (η + δ)) * Y) =
          K * Real.exp (-(c₀ - (η + δ)) * Y) := by
        rw [Finset.sum_mul]
      exact JetBound.of_eventuallyEq hdiff (homitJB.mono (le_of_eq hKexp))
  · obtain ⟨K, H, hFam, hAp⟩ := h.approx c le_rfl
    refine ⟨K, H, hFam, ?_⟩
    intro a sign z hz hready
    have hr : r a sign z =
        complexIndependentJet [slot] (fun y => g a sign z y -
          ∑ t ∈ (s.terms c).attach, weightTerm h a sign z hz t.1 y) := by
      unfold r
      rw [dif_pos hz]
    let ρ := bandRep E a sign z hz
    let x0 := (A.test a).input z
    let rcoef : ∀ t ∈ s.terms c, RepresentativeAt ((s.coef t).fn sign)
        ((E a).lift sign ⟨i.val + 1, hi⟩) x0 :=
      fun t ht => coefRepGet h a sign z hz t (terms_support ht)
    have hEq : (fun y => g a sign z y -
          ∑ t ∈ (s.terms c).attach, weightTerm h a sign z hz t.1 y) =
        (fun y => g a sign z y - ∑ t ∈ (s.terms c).attach,
          bandWeight ρ t.1 y *
            ((s.coef t.1).fn sign).value (rcoef t.1 t.2).representative y) := by
      funext y
      refine congrArg (fun w => g a sign z y - w) ?_
      refine Finset.sum_congr rfl fun t _ => ?_
      exact congrFun (weightTerm_pos h hz (terms_support t.2)) y
    intro w hw
    rw [hr, hEq]
    rw [congrFun (independentJet_append w [slot] (fun y => g a sign z y -
      ∑ t ∈ (s.terms c).attach, bandWeight ρ t.1 y *
        ((s.coef t.1).fn sign).value (rcoef t.1 t.2).representative y)) x0]
    exact hAp a sign z hz hready ρ rcoef (w ++ [slot]) (by
      simp only [List.length_append, List.length_singleton]
      omega)
  · intro a sign z hz
    unfold P Q r
    simp only [dif_pos hz]
    exact pointwise_slot_identity slot h hz

end Hilbert16.OwningSymbols
