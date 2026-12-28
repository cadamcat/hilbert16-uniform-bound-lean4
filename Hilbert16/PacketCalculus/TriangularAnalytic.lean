import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ExponentialTranslation
/-!
# Holomorphic current scales

The zero-prefix backgrounds in the first band are holomorphic by the actual
background atlas root identity. Descending through the triangular equations
then proves that the current scales are holomorphic in independent inputs.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every actual root representative inherits holomorphicity from its
covered central representative. Source: 04-calculus.tex:90–100,141–158. -/
theorem raw_root_analytic (A : PacketAtlas Tag F n b) (sign : Bool)
    (r : (A.raw sign (PacketLabel.root m)).Representative) :
    AnalyticOnNhd ℂ ((A.raw sign (PacketLabel.root m)).value r)
      ((A.raw sign (PacketLabel.root m)).domain r) := by
  intro x hx
  let s := (A.root_coverage sign r x hx).some
  apply (A.central_holomorphic s.representative x s.contains).congr
  filter_upwards [(A.central.domain_open s.representative).mem_nhds s.contains,
    ((A.raw sign (PacketLabel.root m)).domain_open r).mem_nhds hx] with y hy hraw
  exact (A.root_identity sign ((A.raw sign (PacketLabel.root m)).tag r) y
    ⟨r, hraw, rfl⟩ ⟨s.representative, hy, s.same_lift⟩).symm

/-- At index zero the zero prefix is the actual root label. -/
theorem zero_prefix_root (j : Fin m) (hj : j.val = 0) :
    (⟨j.castSucc, (0 : Space j.val)⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨j, hjlt⟩
  dsimp only at hj
  subst j
  exact congrArg (fun α : Space 0 => (⟨0, α⟩ : PacketLabel m))
    (funext fun i => Fin.elim0 i)

/-- Every prefix at index zero is the actual root label. -/
theorem zero_band_label_eq_root (j : Fin m) (hj : j.val = 0) (α : Space j.val) :
    (⟨j.castSucc, α⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨j, hjlt⟩
  dsimp only at hj
  subst j
  exact congrArg (fun β : Space 0 => (⟨0, β⟩ : PacketLabel m))
    (funext fun i => Fin.elim0 i)

/-- First-band background representatives are actual holomorphic roots;
later-band smooth backgrounds are not used in this conclusion.
Source: 04-calculus.tex:141–158,315–354. -/
theorem first_background_analytic (C : PacketCore Tag F n b) (sign : Bool) (i : Fin m)
    (r : (C.background sign C.firstBand i).Representative) :
    AnalyticOnNhd ℂ ((C.background sign C.firstBand i).value r)
      ((C.background sign C.firstBand i).domain r) := by
  have heq : C.background sign C.firstBand i =
      (C.backgroundAtlas i).raw sign (PacketLabel.root m) := by
    rw [C.background_raw_identity, zero_prefix_root C.firstBand C.firstBand_zero]
  revert r
  rw [heq]
  exact raw_root_analytic (C.backgroundAtlas i) sign

/-- Exact triangular flag equations and holomorphic backgrounds make every
current scale holomorphic. The induction uses only strictly later scales.
Source: 04-calculus.tex:315–336. -/
theorem triangular_scales_analytic (U : Set (ComplexSpace (n + k))) (hU : IsOpen U)
    (L B : Fin m → ComplexSpace (n + k) → ℂ)
    (hB : ∀ i, AnalyticOnNhd ℂ (B i) U)
    (hfree : ∀ l, Set.EqOn (fun x => Complex.exp (L (F.freeNode l) x))
      (fun x => x (Fin.natAdd n l)) U)
    (hdep : ∀ i, i ∉ Set.range F.freeNode → Set.EqOn (L i)
      (fun x => (∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l x)) + B i x) U)
    (i : Fin m) : AnalyticOnNhd ℂ (fun x => Complex.exp (L i x)) U := by
  classical
  intro x hx
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      AnalyticAt ℂ (fun y => Complex.exp (L i y)) x := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        apply ((ContinuousLinearMap.proj (Fin.natAdd n l) :
          ComplexSpace (n + k) →L[ℂ] ℂ).analyticAt x).congr
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (hfree l hy).symm
      · have hsum : AnalyticAt ℂ (fun y =>
            ∑ l ∈ Finset.univ.filter (i < ·),
              (F.coefficient i l : ℂ) * Complex.exp (L l y)) x := by
          apply Finset.analyticAt_fun_sum
          intro l hl
          have hil : i < l := (Finset.mem_filter.mp hl).2
          have hlt : m - l.val < r := by have := l.isLt; omega
          exact analyticAt_const.mul (ih _ hlt l rfl)
        apply (hsum.add (hB i x hx)).cexp'.congr
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [hdep i hi hy]
        change Complex.exp ((∑ l ∈ Finset.univ.filter (i < ·),
          (F.coefficient i l : ℂ) * Complex.exp (L l y)) + B i y) =
            Complex.exp ((∑ l, (F.coefficient i l : ℂ) * Complex.exp (L l y)) + B i y)
        rw [triangular_sum]
  exact aux (m - i.val) i rfl

/-- Every independent ambient jet of a holomorphic function on an open set is
itself holomorphic on that open set. -/
theorem analyticOnNhd_complexIndependentJet {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (word : List (ComplexDerivativeSlot d)) :
    AnalyticOnNhd ℂ (complexIndependentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons s rest ih =>
    obtain ⟨i, imaginary⟩ := s
    intro x hx
    let v : ComplexSpace d := Pi.single i (if imaginary then Complex.I else 1)
    let L : (ComplexSpace d →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ v
    have h1 : AnalyticAt ℂ (fderiv ℂ (complexIndependentJet rest f)) x :=
      (ih x hx).fderiv
    have h2 : AnalyticAt ℂ (fun y => fderiv ℂ (complexIndependentJet rest f) y v) x :=
      (L.analyticAt _).comp h1
    refine h2.congr ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    simp only [complexIndependentJet, (ih y hy).differentiableAt.fderiv_restrictScalars ℝ]
    rfl

/-- A holomorphic function has zero independent anti-Cauchy–Riemann defect. -/
theorem analyticAt_inputDefect_zero {d : ℕ} {g : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hg : AnalyticAt ℂ g x) (i : Fin d) :
    inputDefect i g x = 0 := by
  dsimp [inputDefect, complexIndependentJet]
  rw [hg.differentiableAt.fderiv_restrictScalars ℝ]
  change (fderiv ℂ g x) (Pi.single i Complex.I) - Complex.I * (fderiv ℂ g x) (Pi.single i 1) = 0
  have hsmul : (Pi.single i Complex.I : ComplexSpace d) = Complex.I • Pi.single i (1 : ℂ) := by
    ext l
    by_cases hl : l = i <;> simp [hl]
  rw [hsmul, (fderiv ℂ g x).map_smul Complex.I, smul_eq_mul, sub_self]

/-- A holomorphic function of one complex variable has zero real anti-CR defect. -/
theorem analyticAt_pathDefect_zero {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 = 0 := by
  simp only [hf.differentiableAt.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  have hI := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
  simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hI

/-- Ordinary coordinates and free logarithms of a packet test are holomorphic,
hence so is the ambient test input. -/
theorem PacketTest.input_analyticAt {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    AnalyticAt ℂ T.input z := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · apply AnalyticAt.congr (analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a)
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_left]
  · apply AnalyticAt.congr
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).cexp')
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_right]

/-- Any lifted function whose local representatives are holomorphic on their
open domains has zero independent and path source defects on every band room
covered by its evaluation domain. -/
theorem LiftedEvaluation.analyticSourceDefect_zero {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {g : LiftedFunction Tag (n + k)} {D : Set ℂ}
    (E : LiftedEvaluation g D T.input)
    (hholo : ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r))
    (sign : Bool) (j : Fin m)
    (hdom : (T.geometry.room sign j).domain ⊆ D)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect E word direction z = 0 := by
  have hzD : z ∈ D := hdom hz
  obtain ⟨W, r, hW, hzW, -, hlocal⟩ := E.locally_represented z hzD
  have hin : T.input z ∈ g.domain r := (hlocal z ⟨hzW, hzD⟩).1
  have hjet_holo : AnalyticOnNhd ℂ (complexIndependentJet word (g.value r)) (g.domain r) :=
    analyticOnNhd_complexIndependentJet (g.domain_open r) (hholo r) word
  cases direction with
  | independent i =>
    change E.jet ((i, true) :: word) z - Complex.I * E.jet ((i, false) :: word) z = 0
    rw [(hlocal z ⟨hzW, hzD⟩).2 ((i, true) :: word),
      (hlocal z ⟨hzW, hzD⟩).2 ((i, false) :: word)]
    exact analyticAt_inputDefect_zero (hjet_holo (T.input z) hin) i
  | path =>
    have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
    have hroom_open : IsOpen (T.geometry.room sign j).domain :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt ((T.geometry.room sign j).continuous_lower.comp Complex.continuous_re) height).inter
          (isOpen_lt height ((T.geometry.room sign j).continuous_upper.comp Complex.continuous_re)))
    have hopen : IsOpen (W ∩ (T.geometry.room sign j).domain) :=
      hW.inter hroom_open
    have hzU : z ∈ W ∩ (T.geometry.room sign j).domain := ⟨hzW, hz⟩
    have heq : E.jet word =ᶠ[𝓝 z]
        fun w => complexIndependentJet word (g.value r) (T.input w) := by
      filter_upwards [hopen.mem_nhds hzU] with w hw
      exact (hlocal w ⟨hw.1, hdom hw.2⟩).2 word
    have hinputAn : AnalyticAt ℂ T.input z :=
      PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
        (T.geometry.path_domain sign j hz)
    have hcompAn : AnalyticAt ℂ
        (fun w => complexIndependentJet word (g.value r) (T.input w)) z :=
      (hjet_holo (T.input z) hin).comp hinputAn
    exact analyticAt_pathDefect_zero (hcompAn.congr heq.symm)

/-- At band zero (`j.val = 0`), every requested source object (`.raw`,
`.background`, or `.backgroundRaw`) of any `PacketCore` has holomorphic local
representatives and therefore has zero independent and path source defects on
its owning band room. -/
theorem firstBand_atom_sourceDefect_zero {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (hj : j.val = 0)
    (a : PacketAtom C) (ha : RequestedSourceObject R sign j a)
    (hdom : (T.geometry.room sign j).domain ⊆ a.domain E)
    (word : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect (a.evaluation E) word direction z = 0 := by
  rcases ha with ⟨α, rfl, -⟩ | ⟨l, rfl⟩ | ⟨l, α, rfl, -⟩
  · have hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = PacketLabel.root m :=
      zero_band_label_eq_root j hj α
    have hholo : ∀ r, AnalyticOnNhd ℂ ((C.raw sign ⟨j.castSucc, α⟩).value r)
        ((C.raw sign ⟨j.castSucc, α⟩).domain r) :=
      hroot ▸ raw_root_analytic C.toPacketAtlas sign
    exact LiftedEvaluation.analyticSourceDefect_zero (E.raw sign ⟨j.castSucc, α⟩)
      hholo sign j hdom word direction hz
  · have hjF : j = C.firstBand := Fin.ext (hj.trans C.firstBand_zero.symm)
    have hholo : ∀ r, AnalyticOnNhd ℂ ((C.background sign j l).value r)
        ((C.background sign j l).domain r) :=
      hjF ▸ first_background_analytic C sign l
    exact LiftedEvaluation.analyticSourceDefect_zero (E.background sign j l)
      hholo sign j hdom word direction hz
  · have hroot : (⟨j.castSucc, α⟩ : PacketLabel m) = PacketLabel.root m :=
      zero_band_label_eq_root j hj α
    have hholo : ∀ r, AnalyticOnNhd ℂ (((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).value r)
        (((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩).domain r) :=
      hroot ▸ raw_root_analytic (C.backgroundAtlas l) sign
    exact LiftedEvaluation.analyticSourceDefect_zero (E.backgroundRaw l sign ⟨j.castSucc, α⟩)
      hholo sign j hdom word direction hz

/-- When a `UniformPacketBounds` witness has `sourceCount = 0`, every requested
source object has zero source defect on its source region: the admitted part of its owning band
where it is demanded. Source: 03-separation.tex:174–205; 04-calculus.tex:101–127. -/
theorem UniformPacketBounds.sourceDefect_zero_of_sourceCount_zero
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (hcount : B.sourceCount = 0)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom C)
    (ha : RequestedSourceObject R sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (direction : DefectDirection (n + k))
    {z : ℂ} (hz : z ∈ (A.test i).sourceRegion B.threshold sign j a) :
    liftedDefect (a.evaluation (E i)) word direction z = 0 := by
  have hle := B.source_count i sign j a ha word hw direction
  rw [hcount, Nat.le_zero] at hle
  have hexact := (B.sources i sign j a ha word hw direction).exact_sum z hz
  rw [hexact]
  apply Finset.sum_eq_zero
  intro q _
  exact Fin.elim0 (hle ▸ q)

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.raw_root_analytic
#print axioms Hilbert16.PacketCalculus.zero_prefix_root
#print axioms Hilbert16.PacketCalculus.first_background_analytic
#print axioms Hilbert16.PacketCalculus.triangular_scales_analytic
#print axioms Hilbert16.PacketCalculus.analyticOnNhd_complexIndependentJet
#print axioms Hilbert16.PacketCalculus.LiftedEvaluation.analyticSourceDefect_zero
#print axioms Hilbert16.PacketCalculus.firstBand_atom_sourceDefect_zero
#print axioms Hilbert16.PacketCalculus.UniformPacketBounds.sourceDefect_zero_of_sourceCount_zero
