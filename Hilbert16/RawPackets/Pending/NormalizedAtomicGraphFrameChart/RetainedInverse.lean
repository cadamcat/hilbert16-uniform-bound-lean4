import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
/-! # Injectivity of the retained affine and logarithmic changes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The independent real chart lies on its exact linear logarithmic graph.
Source: 02-flags.tex:25–49,109–133. -/
theorem realFlagCoordinates_linearGraph_mem {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : RealFlagCoordinates F n b) (B : Space n →L[ℝ] Space m)
    (hbackground : ∀ t ∈ C.ordinaryDomain, C.background t = B t)
    (x : Space (n + k)) (hx : x ∈ C.domain) :
    Fin.append (fun j => x (Fin.castAdd k j)) (C.scale x) ∈ LinearFlagGraph F B := by
  have hsplit : Fin.append (fun j => x (Fin.castAdd k j))
      (fun j => x (Fin.natAdd n j)) = x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [linearFlagGraph_append]
  intro i hi
  have h := C.dependency _ hx.1 _ hx.2 i hi
  rw [hsplit, hbackground _ hx.1] at h
  exact h

/-- A faithful retained projection and the original invertible affine
change make the real independent chart injective. This is the inverse data
used separately near each anchor for graph recovery.
Source: 02-flags.tex:109–133; 11-counting.tex:670–702,838–854,911–923. -/
theorem retainedAffineMap_injective_of_faithful {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (B : Space E.ordinaryCount →L[ℝ] Space E.scaleCount)
    (hfaithful : FaithfulLinearLogExtension E
      (0 : Space D.ordinaryCount →L[ℝ] Space D.scaleCount) B)
    (hbackground : ∀ t ∈ C.ordinaryDomain, C.background t = B t) :
    InjOn (retainedAffineMap D E C) C.domain := by
  intro x hx y hy hxy
  have hretained := D.coordinateChange.symm.injective hxy
  have hprojection :
      retainedCoordinateProjection E (Fin.append (fun j => x (Fin.castAdd E.freeCount j)) (C.scale x)) =
      retainedCoordinateProjection E (Fin.append (fun j => y (Fin.castAdd E.freeCount j)) (C.scale y)) := by
    rw [retainedCoordinateProjection_append, retainedCoordinateProjection_append]
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, Fin.append_right] using
        congrFun hretained (Fin.natAdd D.scaleCount j)
    · simpa only [Fin.append_left, Fin.append_right] using
        congrFun hretained (Fin.castAdd D.ordinaryCount j)
  have hfull := hfaithful.2
    (realFlagCoordinates_linearGraph_mem C B hbackground x hx)
    (realFlagCoordinates_linearGraph_mem C B hbackground y hy) hprojection
  have hscales : C.scale x = C.scale y := by
    funext j
    simpa only [Fin.append_right] using congrFun hfull (Fin.natAdd E.ordinaryCount j)
  have hsplit : ∀ z : Space (E.ordinaryCount + E.freeCount),
      Fin.append (fun j => z (Fin.castAdd E.freeCount j))
        (fun j => z (Fin.natAdd E.ordinaryCount j)) = z := by
    intro z
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using congrFun hfull (Fin.castAdd E.scaleCount j)
  · have hfx := C.free_identity _ hx.1 _ hx.2 j
    have hfy := C.free_identity _ hy.1 _ hy.2 j
    rw [hsplit x] at hfx
    rw [hsplit y] at hfy
    exact hfx.symm.trans ((congrFun hscales (E.signature.freeNode j)).trans hfy)

end Hilbert16.RawPackets
