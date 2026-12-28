import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Endpoint
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Pending.OuterEndSpec
import Hilbert16.BoxKernels.AdditiveKernel.Pending.RoomState
import Hilbert16.BoxKernels.AdditiveKernel.Pending.WorkingRoom
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
/-!
# The damped additive kernel of a room and its certificate

The admitted domain of a room is cut out by finitely many affine margins.
With the chosen passages and their analytic transfer it is an actual scalar
kernel whose damped additive certificate holds literally, with a uniform
state tube. Rooms below the explicit library room carry the library.
Source: 06-additive.tex:28–61,129–170.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {S : AdditiveASpec}

/-- Margin indices: six scalar margins, two per amplitude and per parameter. -/
abbrev AddMI (s p : ℕ) := Fin 6 ⊕ (Fin s × Bool) ⊕ (Fin p × Bool)

namespace AddRoom

variable (M : AddRoom S)

/-- The affine margins of the admitted domain. -/
def margin : AddMI S.slow.count S.ordinaryDimension → APoint S → ℝ
  | .inl i => fun x =>
      if i = 0 then addInner x - M.thr
      else if i = 1 then addOuter x - 4 * addInner x
      else if i = 2 then M.amp - addDelta x
      else if i = 3 then M.amp + addDelta x
      else if i = 4 then M.amp - addInput x
      else M.amp + addInput x
  | .inr (.inl (j, b)) => fun x => M.amp - (if b then addAmp x j else -addAmp x j)
  | .inr (.inr (l, b)) => fun x =>
      M.pSlack - (if b then addParam x l - S.parameterCenter l
        else -(addParam x l - S.parameterCenter l))

theorem margin_cont (ι : AddMI S.slow.count S.ordinaryDimension) : Continuous (M.margin ι) := by
  have c1 := (addInner_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c2 := (addOuter_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c3 := (addDelta_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c4 := (addAmp_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c5 := (addInput_cont (s := S.slow.count) (p := S.ordinaryDimension))
  have c6 := (addParam_cont (s := S.slow.count) (p := S.ordinaryDimension))
  rcases ι with i | (⟨j, b⟩ | ⟨l, b⟩)
  · simp only [margin]
    split_ifs
    · exact c1.sub continuous_const
    · exact c2.sub (continuous_const.mul c1)
    · exact continuous_const.sub c3
    · exact continuous_const.add c3
    · exact continuous_const.sub c5
    · exact continuous_const.add c5
  · simp only [margin]
    cases b
    · exact continuous_const.sub ((continuous_apply j).comp c4).neg
    · exact continuous_const.sub ((continuous_apply j).comp c4)
  · simp only [margin]
    cases b
    · exact continuous_const.sub (((continuous_apply l).comp c6).sub continuous_const).neg
    · exact continuous_const.sub (((continuous_apply l).comp c6).sub continuous_const)

theorem margin_analytic (ι : AddMI S.slow.count S.ordinaryDimension) (x : APoint S) :
    AnalyticAt ℝ (M.margin ι) x := by
  rcases ι with i | (⟨j, b⟩ | ⟨l, b⟩)
  · simp only [margin]
    split_ifs
    · exact (addInner_analytic S x).sub analyticAt_const
    · exact (addOuter_analytic S x).sub (analyticAt_const.mul (addInner_analytic S x))
    · exact analyticAt_const.sub (addDelta_analytic S x)
    · exact analyticAt_const.add (addDelta_analytic S x)
    · exact analyticAt_const.sub (addInput_analytic S x)
    · exact analyticAt_const.add (addInput_analytic S x)
  · simp only [margin]
    cases b
    · exact analyticAt_const.sub (addAmp_analytic S x j).neg
    · exact analyticAt_const.sub (addAmp_analytic S x j)
  · simp only [margin]
    cases b
    · exact analyticAt_const.sub ((addParam_analytic S x l).sub analyticAt_const).neg
    · exact analyticAt_const.sub ((addParam_analytic S x l).sub analyticAt_const)

theorem abs_lt_iff_margins {a r : ℝ} : |a| < r ↔ 0 < r - a ∧ 0 < r + a := by
  rw [abs_lt]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem mem_domain_iff (x : APoint S) :
    x ∈ M.domain ↔ ∀ ι, 0 < M.margin ι x := by
  have hamp := M.amp_pos
  have hps := M.pSlack_pos
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ ι
    rcases ι with i | (⟨j, b⟩ | ⟨l, b⟩)
    · simp only [margin]
      have h3' := abs_lt_iff_margins.mp h3
      have h5' := abs_lt_iff_margins.mp h5
      fin_cases i <;> simp <;> linarith [h3'.1, h3'.2, h5'.1, h5'.2]
    · simp only [margin]
      have hj : |addAmp x j| < M.amp := by
        have := (pi_norm_lt_iff hamp).mp h4 j
        rwa [Real.norm_eq_abs] at this
      have := abs_lt_iff_margins.mp hj
      cases b <;> simp <;> linarith [this.1, this.2]
    · simp only [margin]
      have hl : |addParam x l - S.parameterCenter l| < M.pSlack := by
        have := (pi_norm_lt_iff hps).mp h6 l
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have := abs_lt_iff_margins.mp hl
      cases b <;> simp <;> linarith [this.1, this.2]
  · intro h
    have m : ∀ i : Fin 6, 0 < M.margin (.inl i) x := fun i => h (.inl i)
    have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3; have m4 := m 4
    have m5 := m 5
    simp [margin] at m0 m1 m2 m3 m4 m5
    refine ⟨by linarith, by linarith, abs_lt_iff_margins.mpr ⟨by linarith, by linarith⟩, ?_,
      abs_lt_iff_margins.mpr ⟨by linarith, by linarith⟩, ?_⟩
    · refine (pi_norm_lt_iff hamp).mpr fun j => ?_
      have a1 := h (.inr (.inl (j, true)))
      have a2 := h (.inr (.inl (j, false)))
      simp [margin] at a1 a2
      rw [Real.norm_eq_abs]
      exact abs_lt_iff_margins.mpr ⟨by linarith, by linarith⟩
    · refine (pi_norm_lt_iff hps).mpr fun l => ?_
      have a1 := h (.inr (.inr (l, true)))
      have a2 := h (.inr (.inr (l, false)))
      simp [margin] at a1 a2
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact abs_lt_iff_margins.mpr ⟨by linarith, by linarith⟩

/-- The damped additive kernel of a room. -/
def kernel : ScalarKernel (addDim S.slow.count S.ordinaryDimension) where
  kind := .additive
  role := addRole
  domain := M.domain
  domain_open := M.domain_open
  marginCount := Fintype.card (AddMI S.slow.count S.ordinaryDimension)
  margin := fun j => M.margin ((Fintype.equivFin _).symm j)
  margin_analytic := fun j x _ => M.margin_analytic _ x
  margin_positive := fun x hx j => (M.mem_domain_iff x).mp hx _
  positive_margin_complete := by
    intro ps b _ hlim hm
    refine (M.mem_domain_iff b).mpr fun ι => ?_
    obtain ⟨c, hc, hle⟩ := hm (Fintype.equivFin _ ι)
    simp only [Equiv.symm_apply_apply] at hle
    have hlim' := ((M.margin_cont ι).tendsto b).comp hlim
    exact hc.trans_le (ge_of_tendsto hlim' (Eventually.of_forall hle))
  stateDomain := stateDom
  stateDomain_open := stateDom_open
  field := fun w => addField S w.1 w.2.1 w.2.2
  field_analytic := fun w hw => addField_analytic S w hw.1
  input := addInput
  input_analytic := fun x _ => addInput_analytic S x
  solution := M.solution
  solution_initial := fun x hx => (M.solution_spec hx).1
  solution_room := fun x hx t ht => M.solution_stateDom hx ht
  solution_derivative := fun x hx t ht => ((M.solution_spec hx).2 t ht).1
  transfer := fun x => M.solution x 1
  transfer_identity := fun _ _ => rfl
  transfer_analytic := M.transfer_analytic

theorem kernel_domain : M.kernel.domain = M.domain := rfl

theorem kernel_transfer (x : APoint S) : M.kernel.transfer x = M.solution x 1 := rfl

/-- The half state disk around every passage is a uniform state room. -/
theorem stateRoom : UniformKernelStateRoom M.kernel := by
  refine ⟨S.stateRadius / 2, by linarith [S.stateRadius_positive], ?_⟩
  intro x hx t ht z hz
  have hb := ((M.solution_spec hx).2 t ht).2
  have hz' : |z - M.solution x t| < S.stateRadius / 2 := hz
  have hzl : |z| < S.stateRadius := by
    have := abs_sub_abs_le_abs_sub z (M.solution x t)
    linarith [S.stateRadius_positive]
  exact ⟨M.stateDomain_mem hx ht hzl, hzl⟩

/-- The damped additive certificate of the room's kernel. -/
def certificate : AdditiveACertificate M.kernel S where
  kind_eq := rfl
  layout := addEquiv _ _
  threshold := M.thr
  threshold_large := M.thr_large
  amplitude := M.amp
  amplitude_positive := M.amp_pos
  amplitude_small := M.amp_small
  parameterSlack := M.pSlack
  parameterSlack_positive := M.pSlack_pos
  parameterSlack_small := M.pSlack_small
  outerEndpoint := addEnd S
  endpoint_analytic := fun x hx => addEnd_analytic S (M.domain_triple hx)
  endpoint := by
    intro x hx
    obtain ⟨h0, h1, h2⟩ := M.domain_triple hx
    have h := outerEnd_spec h0 h1 h2
    exact ⟨h.1, h.2.1⟩
  admitted := fun x => Iff.rfl
  input_identity := fun _ _ => rfl
  trajectory_room := by
    intro x hx t ht
    have := ((M.solution_spec hx).2 t ht).2
    show |M.solution x t| < S.stateRadius
    linarith [S.stateRadius_positive]
  field_identity := fun _ _ _ _ _ => rfl

/-- An admitted primitive from a room with its library. -/
def admitted (L : RetestablePrimitiveLibrary (.additiveA S M.certificate)) :
    AdmittedPrimitive (addDim S.slow.count S.ordinaryDimension) where
  kernel := M.kernel
  model := .additiveA S M.certificate
  library := L
  state_room := M.stateRoom
  working_room := M.workingRoom_bounds

end AddRoom

end Hilbert16.BoxKernels
