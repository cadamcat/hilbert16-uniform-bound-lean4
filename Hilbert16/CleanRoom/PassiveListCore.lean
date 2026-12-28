import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PassivePull
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRegime
/-! # The frame of a passive extension

The passive extension of a field reads only its core, so fields with one core have one passive
extension. A field whose core is an atom of a frame extends to an atom of the extended frame,
with the extended backgrounds, logarithms, lifts and free room of the frame. The points of any
regime of the core, with the passive inputs inserted, are a regime of the extension with the
same flag.
Source: `03-separation.tex:78–86`; `04-calculus.tex:34–42,95–109,223–241,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Fields with one core have one passive extension. -/
theorem passiveCore_congr {P P' : RealPacketField Tag F n b} (h : P.core = P'.core) (q : ℕ) (r : Space q) :
    passiveCore P q r = passiveCore P' q r := by
  cases P
  cases P'
  cases h
  rfl

/-- A field whose core is an atom of a frame extends to an atom of the extended frame. -/
def passiveFrameAtom {C : RealPacketField Tag F n b} (Y : FrameAtom C.core) (P : RealPacketField Tag F n b)
    (hP : P.core = Y.core) (q : ℕ) (r : Space q) : FrameAtom (passiveCore C q r) where
  core := passiveCore P q r
  backgroundAtlas_frame := by
    have h : P.core.backgroundAtlas = C.core.backgroundAtlas :=
      (congrArg (fun c : PacketCore Tag F n b => c.backgroundAtlas) hP).trans Y.backgroundAtlas_frame
    exact congrArg (fun g => fun l => passiveAtlas (k := k) r (g l)) h
  background_frame := by
    have h : P.core.background = C.core.background :=
      (congrArg (fun c : PacketCore Tag F n b => c.background) hP).trans Y.background_frame
    exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) h
  logarithm_frame := by
    have h : P.core.logarithm = C.core.logarithm :=
      (congrArg (fun c : PacketCore Tag F n b => c.logarithm) hP).trans Y.logarithm_frame
    exact congrArg (fun g => fun sign j l => passivePull n q k (g sign j l)) h
  realLift_frame := by
    have h : P.core.realLift = C.core.realLift :=
      (congrArg (fun c : PacketCore Tag F n b => c.realLift) hP).trans Y.realLift_frame
    exact congrArg (fun g => g ∘ passiveInputProjection (𝕜 := ℝ) n q k) h
  freeDomain_frame :=
    (congrArg (fun c : PacketCore Tag F n b => c.freeDomain) hP).trans Y.freeDomain_frame

theorem passiveFrameAtom_core {C : RealPacketField Tag F n b} (Y : FrameAtom C.core) (P : RealPacketField Tag F n b)
    (hP : P.core = Y.core) (q : ℕ) (r : Space q) : (passiveFrameAtom Y P hP q r).core = passiveCore P q r :=
  rfl

/-- The real room of the extended context lies in that of an extended atom. -/
theorem passive_room {C P : RealPacketField Tag F n b} (h : C.core.realDomain ⊆ P.core.realDomain) (q : ℕ)
    (r : Space q) : (passiveCore C q r).realDomain ⊆ (passiveCore P q r).realDomain :=
  preimage_mono h

/-- The points of a regime of the core with the passive inputs inserted at `r`, with the same flag,
are a regime of the passive extension; they project to the old points. -/
theorem passiveRegime_of (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) (q : ℕ) (r : Space q) :
    ∃ G : PacketRegimeWitness (passiveCore P q r),
      ∀ a, passiveInputProjection (𝕜 := ℝ) n q k (G.point a) = A.point a := by
  let point : ℕ → Space ((n + q) + k) := fun a =>
    Fin.append (Fin.append (fun j : Fin n => A.point a (Fin.castAdd k j)) r) (fun j : Fin k => A.point a (Fin.natAdd n j))
  have hprojection (a : ℕ) : passiveInputProjection (𝕜 := ℝ) n q k (point a) = A.point a := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simp [point, passiveInputProjection_ordinary]
    · intro j
      simp [point, passiveInputProjection_free]
  have hprojectedAdmissible (a : ℕ) : passiveInputProjection (𝕜 := ℝ) n q k (point a) ∈ P.core.realDomain := by
    rw [hprojection]
    exact A.admissible a
  have hprojectedPoint (a : ℕ) :
      (⟨passiveInputProjection (𝕜 := ℝ) n q k (point a), hprojectedAdmissible a⟩ :
          {x : Space (n + k) // x ∈ P.core.realDomain}) = ⟨A.point a, A.admissible a⟩ :=
    Subtype.ext (hprojection a)
  refine ⟨{
    point := point
    admissible := ?_
    ordinary_converges := ?_
    flag := A.flag
    flag_saturated := A.flag_saturated
    flag_scale := ?_
    flag_background := ?_ }, hprojection⟩
  · intro a
    change passiveInputProjection (𝕜 := ℝ) n q k (point a) ∈ P.core.realDomain
    rw [hprojection]
    exact A.admissible a
  · apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro j
      simpa [point] using (tendsto_pi_nhds.mp A.ordinary_converges j)
    · intro j
      simp [point]
  · intro a i
    have hlogarithm :
        (P.core.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k (point a)) (hprojectedAdmissible a) i).value.re =
          (P.core.realLogarithm (A.point a) (A.admissible a) i).value.re :=
      congrArg (fun x : {x : Space (n + k) // x ∈ P.core.realDomain} =>
        (P.core.realLogarithm x.val x.property i).value.re) (hprojectedPoint a)
    change A.flag.scale a i = Real.exp ((passiveRepresentativeAt
      (P.core.realLogarithm (passiveInputProjection (𝕜 := ℝ) n q k (point a)) (hprojectedAdmissible a) i)).value.re)
    rw [passiveRepresentativeAt_value, hlogarithm]
    exact A.flag_scale a i
  · intro a i
    have hbackground :
        (P.core.realBackground (passiveInputProjection (𝕜 := ℝ) n q k (point a)) (hprojectedAdmissible a) i).value.re =
          (P.core.realBackground (A.point a) (A.admissible a) i).value.re :=
      congrArg (fun x : {x : Space (n + k) // x ∈ P.core.realDomain} =>
        (P.core.realBackground x.val x.property i).value.re) (hprojectedPoint a)
    change A.flag.background a i = (passiveRepresentativeAt
      (P.core.realBackground (passiveInputProjection (𝕜 := ℝ) n q k (point a)) (hprojectedAdmissible a) i)).value.re
    rw [passiveRepresentativeAt_value, hbackground]
    exact A.flag_background a i

#print axioms passiveCore_congr
#print axioms passiveFrameAtom
#print axioms passiveRegime_of

end Hilbert16.CleanRoom.PassiveLaw
