import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.Pending.SymbolScaleGerms
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Slot derivatives of the flag identities of the current scales

Source: 04-calculus.tex:356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Take the open neighbourhood on which `symbolScale_germs` holds (part 1 for a dependent node,
part 2 for a free node); on it the functions agree, so their slot jets agree at every point of it
(`complexIndependentJet_congr` at each such point). Then differentiate: `independentJet_exp_slot`
(ExponentialMonomial/RemainderJets.lean) for `exp ∘ h`, the slot jet of a finite sum of constant
multiples (`independentJet_add`, PacketCalculus/AmbientJetProducts.lean;
`independentJet_const_mul`), and `exp(Σ a Z_q + b) = Z_l` back on that neighbourhood. For a free
node the coordinate is linear, so its slot jet is the constant `freeSlotConstant slot (freeNode e)`
(`F.freeNode` is injective, so the chosen preimage is `e`).
Tools: `CurrentRoom.flag_equations` (PacketCalculus/CurrentMonomial.lean), `scaleValue`,
`scale_overlap` (PacketCalculus/OwningScaleFunctions.lean), `owningDerivativeValue`
(PacketCalculus/OwningDerivativeFunctions.lean), `C.background_raw_identity`,
`bandScale_local_coverage`, `LiftedFunction.overlap` (two representatives at one lift agree on
the intersection of their open domains, so `repValue` germs at a point do not depend on the
representative), `F.triangular`. -/

private theorem jet_exp_slot {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => Complex.exp (f y)) x =
      Complex.exp (f x) * complexIndependentJet [slot] f x := by
  rcases slot with ⟨j, imaginary⟩
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hexp := hdiff.hasFDerivAt.cexp
  change fderiv ℝ (fun y => Complex.exp (f y)) x
      (Pi.single j (if imaginary then Complex.I else 1)) =
    Complex.exp (f x) *
      fderiv ℝ f x (Pi.single j (if imaginary then Complex.I else 1))
  rw [hexp.fderiv]
  simp only [smul_apply, smul_eq_mul]

private theorem jet_const_mul_slot {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => c * f y) x =
      c * complexIndependentJet [slot] f x := by
  rcases slot with ⟨j, imaginary⟩
  have hdf : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  change fderiv ℝ (fun y => c * f y) x
      (Pi.single j (if imaginary then Complex.I else 1)) =
    c * fderiv ℝ f x (Pi.single j (if imaginary then Complex.I else 1))
  rw [fderiv_const_mul hdf c]
  simp only [smul_apply, smul_eq_mul]

private theorem jet_zero_slot {d : ℕ} (slot : ComplexDerivativeSlot d) (x : ComplexSpace d) :
    complexIndependentJet [slot] (0 : ComplexSpace d → ℂ) x = 0 := by
  rcases slot with ⟨j, imaginary⟩
  change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x
      (Pi.single j (if imaginary then Complex.I else 1)) = 0
  rw [fderiv_const_apply]
  rfl

private theorem jet_finset_sum_slot {d : ℕ} {ι : Type*} {s : Finset ι}
    {A : ι → ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hA : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A i) U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => ∑ i ∈ s, A i y) x =
      ∑ i ∈ s, complexIndependentJet [slot] (A i) x := by
  classical
  revert hA
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    exact jet_zero_slot slot x
  | @insert a s ha ih =>
    intro hA
    have hAa : ContDiffOn ℝ (⊤ : ℕ∞) (A a) U := hA a (Finset.mem_insert_self a s)
    have hAs : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A i) U :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ s, A i y) U :=
      ContDiffOn.sum hAs
    have hfun : (fun y => ∑ i ∈ insert a s, A i y) =
        fun y => A a y + ∑ i ∈ s, A i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha, independentJet_add hU hAa hsum [slot] hx]
    exact congrArg (fun t => complexIndependentJet [slot] (A a) x + t) (ih hAs)

private theorem jet_coordinate {d : ℕ} (slot : ComplexDerivativeSlot d) (j : Fin d)
    (x : ComplexSpace d) :
    complexIndependentJet [slot] (fun y => y j) x =
      (Pi.single slot.1 (if slot.2 then Complex.I else 1) : ComplexSpace d) j := by
  change fderiv ℝ (ContinuousLinearMap.proj j : ComplexSpace d →L[ℝ] ℂ) x _ = _
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem sum_eventually {d : ℕ} {ι : Type*} {s : Finset ι}
    {f g : ι → ComplexSpace d → ℂ} {x : ComplexSpace d}
    (h : ∀ i ∈ s, f i =ᶠ[nhds x] g i) :
    (fun y => ∑ i ∈ s, f i y) =ᶠ[nhds x] fun y => ∑ i ∈ s, g i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact EventuallyEq.rfl
  | @insert a s ha ih =>
    have hfa := h a (Finset.mem_insert_self a s)
    have hrest := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [hfa, hrest] with y hy1 hy2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hy1, hy2]

/-- Transporting a lifted function along an equality preserves its value function. -/
private theorem cast_value_fun {d : ℕ} {g h : LiftedFunction Tag d}
    (heq : g = h) {lift : Tag} {x : ComplexSpace d} (r : RepresentativeAt g lift x) :
    h.value (r.cast heq).representative = g.value r.representative := by
  cases heq
  rfl

private theorem repValue_scale_germ (C : PacketCore Tag F n b) (sign : Bool) (j i : Fin m)
    (room : CurrentRoom C sign j) (lift : Tag) (htag : room.lift = lift)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    repValue (bandScale C sign j i) lift x =ᶠ[nhds x] room.scaleValue i := by
  classical
  have hne : Nonempty (RepresentativeAt (bandScale C sign j i) lift x) :=
    ⟨⟨room, hx, htag⟩⟩
  have hfun : repValue (bandScale C sign j i) lift x =
      (bandScale C sign j i).value hne.some.representative := by
    simp only [repValue, dif_pos hne]
  rw [hfun]
  filter_upwards
    [((bandScale C sign j i).domain_open hne.some.representative).mem_nhds hne.some.contains,
      room.domain_open.mem_nhds hx] with y hy1 hy2
  exact (bandScale C sign j i).overlap hne.some.representative room
    (hne.some.same_lift.trans htag.symm) ⟨hy1, hy2⟩

private theorem repValue_background_germ (C : PacketCore Tag F n b) (sign : Bool) (j l : Fin m)
    (room : CurrentRoom C sign j) (lift : Tag) (htag : room.lift = lift)
    (x : ComplexSpace (n + k)) (hx : x ∈ room.domain) :
    repValue ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) lift x =ᶠ[nhds x]
      (C.background sign j l).value (room.background l) := by
  classical
  let raw := (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩
  have hraw : C.background sign j l = raw := C.background_raw_identity sign j l
  let src : RepresentativeAt (C.background sign j l) lift x :=
    ⟨room.background l, ((room.mem_domain x).mp hx).2 l, (room.background_lift l).trans htag⟩
  let dst : RepresentativeAt raw lift x := src.cast hraw
  have hne : Nonempty (RepresentativeAt raw lift x) := ⟨dst⟩
  have hfun : repValue raw lift x = raw.value hne.some.representative := by
    simp only [repValue, dif_pos hne]
  rw [hfun]
  have hagree : raw.value hne.some.representative =ᶠ[nhds x] raw.value dst.representative := by
    filter_upwards [(raw.domain_open hne.some.representative).mem_nhds hne.some.contains,
      (raw.domain_open dst.representative).mem_nhds dst.contains] with y hy1 hy2
    exact raw.overlap hne.some.representative dst.representative
      (hne.some.same_lift.trans dst.same_lift.symm) ⟨hy1, hy2⟩
  have hcast : raw.value dst.representative =
      (C.background sign j l).value (room.background l) :=
    cast_value_fun hraw src
  filter_upwards [hagree] with y hy
  rw [hy]
  exact congrFun hcast y

/-- On the open common room a dependent scale is the exponential of its flag
combination of the scales and its background. -/
private theorem scale_exp_on_room {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (room : CurrentRoom C sign band) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    {y : ComplexSpace (n + k)} (hy : y ∈ room.domain) :
    room.scaleValue l y =
      Complex.exp ((∑ q, (F.coefficient l q : ℂ) * room.scaleValue q y) +
        (C.background sign band l).value (room.background l) y) := by
  unfold CurrentRoom.scaleValue
  exact congrArg Complex.exp ((room.flag_equations y hy).2 l hl)

/-- One slot derivative of a dependent scale on the common room. -/
private theorem dependent_scale_slot {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (room : CurrentRoom C sign band) (l : Fin m) (hl : l ∉ Set.range F.freeNode)
    (slot : ComplexDerivativeSlot (n + k)) {y : ComplexSpace (n + k)} (hy : y ∈ room.domain) :
    complexIndependentJet [slot] (room.scaleValue l) y =
      room.scaleValue l y *
        ((∑ q, (F.coefficient l q : ℂ) *
            complexIndependentJet [slot] (room.scaleValue q) y) +
          complexIndependentJet [slot]
            ((C.background sign band l).value (room.background l)) y) := by
  let bg : ComplexSpace (n + k) → ℂ :=
    (C.background sign band l).value (room.background l)
  let lin : ComplexSpace (n + k) → ℂ :=
    fun w => ∑ q, (F.coefficient l q : ℂ) * room.scaleValue q w
  let exponent : ComplexSpace (n + k) → ℂ := fun w => lin w + bg w
  have hbg : ContDiffOn ℝ (⊤ : ℕ∞) bg room.domain :=
    ((C.background sign band l).smooth (room.background l)).mono
      (fun w hw => ((room.mem_domain w).mp hw).2 l)
  have hlin : ContDiffOn ℝ (⊤ : ℕ∞) lin room.domain :=
    ContDiffOn.sum fun q _ => contDiffOn_const.mul (room.scale_smooth q)
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) exponent room.domain := hlin.add hbg
  have hscale : room.scaleValue l =ᶠ[nhds y] fun w => Complex.exp (exponent w) := by
    filter_upwards [room.domain_open.mem_nhds hy] with w hw
    rw [scale_exp_on_room room l hl hw]
  have hjet :=
    (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hscale [slot]).self_of_nhds
  rw [hjet, jet_exp_slot room.domain_open hexp slot hy]
  have hval : Complex.exp (exponent y) = room.scaleValue l y := by
    rw [scale_exp_on_room room l hl hy]
  rw [hval]
  congr 1
  rw [independentJet_add room.domain_open hlin hbg [slot] hy]
  congr 1
  unfold lin
  rw [jet_finset_sum_slot room.domain_open
    (fun q _ => contDiffOn_const.mul (room.scale_smooth q)) slot hy]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact jet_const_mul_slot room.domain_open (room.scale_smooth q)
    (F.coefficient l q : ℂ) slot hy

/-- The slot jet of a free coordinate is the constant recorded by `freeSlotConstant`. -/
private theorem freeSlotConstant_coordinate (slot : ComplexDerivativeSlot (n + k)) (e : Fin k)
    (y : ComplexSpace (n + k)) :
    complexIndependentJet [slot] (fun w => w (Fin.natAdd n e)) y =
      freeSlotConstant (F := F) slot (F.freeNode e) := by
  classical
  have hmem : F.freeNode e ∈ Set.range F.freeNode := ⟨e, rfl⟩
  rw [jet_coordinate slot (Fin.natAdd n e) y, freeSlotConstant, dif_pos hmem]
  have hc : hmem.choose = e := F.freeNode.injective hmem.choose_spec
  rw [hc, jet_coordinate slot (Fin.natAdd n e) 0]

/-- At a point of a band room, read at the band lift: the slot derivative of the scale of a
dependent node is the scale times the flag combination of the slot derivatives and the slot
derivative of the background; that of a free node is a constant. -/
theorem symbolScale_derivGerms (C : PacketCore Tag F n b) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    (∀ l, l ∉ Set.range F.freeNode →
      complexIndependentJet [slot] (repValue (bandScale C sign j l) (E.lift sign j) (T.input z))
        =ᶠ[nhds (T.input z)] fun y =>
          repValue (bandScale C sign j l) (E.lift sign j) (T.input z) y *
            ((∑ q, (F.coefficient l q : ℂ) * complexIndependentJet [slot]
              (repValue (bandScale C sign j q) (E.lift sign j) (T.input z)) y) +
            complexIndependentJet [slot] (repValue ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
              (E.lift sign j) (T.input z)) y)) ∧
    (∀ e : Fin k,
      complexIndependentJet [slot] (repValue (bandScale C sign j (F.freeNode e)) (E.lift sign j)
        (T.input z)) =ᶠ[nhds (T.input z)] fun _ => freeSlotConstant (F := F) slot (F.freeNode e)) := by
  classical
  set x : ComplexSpace (n + k) := T.input z
  obtain ⟨_, room, _, hzW, htag, hcov⟩ := bandScale_local_coverage E sign j j z hz
  have hx : x ∈ room.domain := hcov z ⟨hzW, hz⟩
  have hscale_ev : ∀ q : Fin m,
      repValue (bandScale C sign j q) (E.lift sign j) x =ᶠ[nhds x] room.scaleValue q :=
    fun q => repValue_scale_germ C sign j q room (E.lift sign j) htag x hx
  have hscale_jet : ∀ q : Fin m,
      complexIndependentJet [slot]
          (repValue (bandScale C sign j q) (E.lift sign j) x) =ᶠ[nhds x]
        complexIndependentJet [slot] (room.scaleValue q) :=
    fun q => Hilbert16.Blueprint.complexIndependentJet_eventuallyEq (hscale_ev q) [slot]
  refine ⟨fun l hl => ?_, fun e => ?_⟩
  · have hbg_ev := repValue_background_germ C sign j l room (E.lift sign j) htag x hx
    have hbg_jet :=
      Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hbg_ev [slot]
    have hpoint : complexIndependentJet [slot] (room.scaleValue l) =ᶠ[nhds x]
        (fun y => room.scaleValue l y *
          ((∑ q, (F.coefficient l q : ℂ) *
              complexIndependentJet [slot] (room.scaleValue q) y) +
            complexIndependentJet [slot]
              ((C.background sign j l).value (room.background l)) y)) := by
      filter_upwards [room.domain_open.mem_nhds hx] with y hy
      exact dependent_scale_slot room l hl slot hy
    have hleft := (hscale_jet l).trans hpoint
    have hterms : ∀ q : Fin m,
        (fun y => (F.coefficient l q : ℂ) *
            complexIndependentJet [slot] (room.scaleValue q) y) =ᶠ[nhds x]
          fun y => (F.coefficient l q : ℂ) *
            complexIndependentJet [slot]
              (repValue (bandScale C sign j q) (E.lift sign j) x) y := by
      intro q
      filter_upwards [(hscale_jet q).symm] with y hy
      rw [hy]
    have hsum := sum_eventually (s := (Finset.univ : Finset (Fin m))) (fun q _ => hterms q)
    refine hleft.trans ?_
    filter_upwards [(hscale_ev l).symm, hsum, hbg_jet.symm] with y hys hsumy hbgy
    rw [hys, hsumy, hbgy]
  · have hcoord := room.free_scale_germ e x hx
    have hjet := Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
      ((hscale_ev (F.freeNode e)).trans hcoord) [slot]
    filter_upwards [hjet] with y hy
    rw [hy]
    exact freeSlotConstant_coordinate slot e y

end Hilbert16.OwningSymbols
