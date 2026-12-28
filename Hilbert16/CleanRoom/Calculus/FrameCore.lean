import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.WideCore
import Hilbert16.CleanRoom.Room
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-! # The zero scalar over a frame

The backgrounds and the logarithms of a chart are defined on complex domains. When they have real values at one
locally constant determination over a product room, the zero scalar with this frame is a packet on this room. It
carries the frame to rooms which the original scalars of the chart need not reach.
Source: `02-flags.tex:33–49`; `04-calculus.tex:46–77,90–158,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero function at every determination. -/
def zeroLifted (Tag : Type) (d : ℕ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

/-- The zero expansion with its raw functions. Source: `04-calculus.tex:90–122`. -/
def zeroAtlas (Tag : Type) (F : FlagSignature m k) (n : ℕ) (b : Space n) : PacketAtlas Tag F n b where
  tree := {
    children := fun _ _ _ => ∅
    children_left_finite := fun _ _ _ _ => by simp
    array := fun _ => 0
    absent_leaf := fun _ _ _ _ => rfl }
  raw := fun _ _ => zeroLifted Tag (n + k)
  raw_independent := fun _ _ _ _ _ _ _ _ _ => rfl
  central := zeroLifted Tag (n + k)
  central_holomorphic := fun _ => analyticOnNhd_const
  root_coverage := fun _ r _ _ => ⟨⟨r, mem_univ _, rfl⟩⟩
  root_identity := fun _ _ _ _ _ => rfl
  coefficient := fun _ _ => {
    domain := univ
    domain_open := isOpen_univ
    contains_germ := mem_univ _
    value := fun _ => 0
    analytic := analyticOnNhd_const
    coefficient_germ := rfl }
  terminal_identity := fun _ _ _ _ _ _ => rfl
  absent_raw := fun _ _ _ _ _ _ _ _ => rfl

/-- Real values of the frame of a chart over a product room, at one locally constant determination.
Source: `02-flags.tex:33–49`; `04-calculus.tex:90–158`. -/
structure FrameRoom (Z : PacketCore Tag F n b) (U : Set (Space n)) (V : Set (Space k)) where
  open_ordinary : IsOpen U
  contains : b ∈ U
  open_free : IsOpen V
  tag : Space (n + k) → Tag
  fixed : ∀ x ∈ productSet U V, ∀ᶠ y in 𝓝 x, tag y = tag x
  logs : Space (n + k) → Space m
  logs_analytic : AnalyticOnNhd ℝ logs (productSet U V)
  logarithm : ∀ x ∈ productSet U V, ∀ i, ∃ r : RepresentativeAt (Z.logarithm true Z.firstBand i) (tag x)
    (fun j => (x j : ℂ)), r.value = (logs x i : ℂ)
  backs : Space (n + k) → Space m
  backs_analytic : AnalyticOnNhd ℝ backs (productSet U V)
  background : ∀ x ∈ productSet U V, ∀ i, ∃ r : RepresentativeAt (Z.background true Z.firstBand i) (tag x)
    (fun j => (x j : ℂ)), r.value = (backs x i : ℂ)
  bound : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ productSet U V, ∀ i, |backs x i| ≤ M

/-- The zero scalar with the frame of a chart on a room of real values of this frame.
Source: `04-calculus.tex:46–77,90–158`. -/
def frameCore (Z : PacketCore Tag F n b) {U : Set (Space n)} {V : Set (Space k)} (R : FrameRoom Z U V) :
    PacketCore Tag F n b :=
  { zeroAtlas Tag F n b with
    PrimitiveLift := Z.PrimitiveLift
    primitiveLift := Z.primitiveLift
    backgroundAtlas := Z.backgroundAtlas
    background_positive := Z.background_positive
    background_nonnegative_children := Z.background_nonnegative_children
    background := Z.background
    background_raw_identity := Z.background_raw_identity
    background_independent := Z.background_independent
    logarithm := Z.logarithm
    flag_identity := Z.flag_identity
    firstBand := Z.firstBand
    firstBand_zero := Z.firstBand_zero
    realDomain := productSet U V
    realDomain_open := productSet_open U V R.open_ordinary R.open_free
    ordinaryDomain := U
    ordinaryDomain_open := R.open_ordinary
    ordinary_contains := R.contains
    freeDomain := V
    freeDomain_open := R.open_free
    real_domain_product := fun _ => Iff.rfl
    realLift := R.tag
    realLift_locally_fixed := fun x hx => by
      obtain ⟨O, sub, opened, mem⟩ := mem_nhds_iff.mp (R.fixed x hx)
      exact ⟨O ∩ productSet U V, opened.inter (productSet_open U V R.open_ordinary R.open_free), ⟨mem, hx⟩,
        fun y hy => ⟨hy.2, sub hy.1⟩⟩
    realCentral := fun x _ => ⟨R.tag x, mem_univ _, rfl⟩
    realRawRoot := fun _ x _ => ⟨⟨R.tag x, mem_univ _, rfl⟩⟩
    realFunction := fun _ => 0
    realFunction_analytic := analyticOnNhd_const
    realFunction_identity := fun _ _ => rfl
    realLogarithm := fun x hx i => (R.logarithm x hx i).choose
    realBackground := fun x hx i => (R.background x hx i).choose
    realScaleFunction := fun x i => Real.exp (R.logs x i)
    realScale_analytic := fun x hx => analyticAt_pi_iff.mpr fun i =>
      (analyticAt_pi_iff.mp (R.logs_analytic x hx) i).rexp
    realScale_identity := fun x hx i => by
      rw [(R.logarithm x hx i).choose_spec, Complex.ofReal_re]
    realBackgroundFunction := R.backs
    realBackground_analytic := R.backs_analytic
    realBackground_identity := fun x hx i => (R.background x hx i).choose_spec
    real_logarithm_values := fun x hx i => by
      rw [(R.logarithm x hx i).choose_spec, Complex.ofReal_im]
    real_background_values := fun x hx i => by
      rw [(R.background x hx i).choose_spec, Complex.ofReal_im]
    real_background_bounded := by
      obtain ⟨M, positive, bound⟩ := R.bound
      refine ⟨M, positive, fun x hx i => ?_⟩
      rw [(R.background x hx i).choose_spec, Complex.norm_real]
      exact bound x hx i
    Cutoff := PEmpty
    cutoff := fun c => c.elim
    cutoff_real := fun c => c.elim }

#print axioms frameCore

end Hilbert16.CleanRoom
