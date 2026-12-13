/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Michael Douglas, ModularPhysics Contributors
-/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightman
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanSpatialMomentum
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ForwardTubeLorentz
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanTubeIdentity
public import OSReconstruction.Wightman.Reconstruction.WickRotation.BHWReducedExtension
public import Init
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanBase
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.Reconstruction.WickRotation.SchwingerAxioms
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.SCV.LaplaceHolomorphic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.PaleyWienerSchwartz
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.Wightman.SchwartzTensorProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section

open scoped Classical NNReal
open BigOperators Finset

noncomputable section

variable {d : ℕ} [NeZero d]
























def timeReflectionNHomeomorph_local {n : ℕ} :
    NPointDomain d n ≃ₜ NPointDomain d n where
  toFun := timeReflectionN d
  invFun := timeReflectionN d
  left_inv x := by
    funext i
    exact timeReflection_timeReflection d (x i)
  right_inv x := by
    funext i
    exact timeReflection_timeReflection d (x i)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro μ
    unfold timeReflectionN timeReflection
    split <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro μ
    unfold timeReflectionN timeReflection
    split <;> fun_prop

/-- Ordered positive-time support forces the OS-conjugated left factor onto the
strict ordered negative-time region, hence away from the coincidence locus. -/
theorem VanishesToInfiniteOrderOnCoincidence_osConj_of_tsupport_subset_orderedPositiveTimeRegion_local
    {n : ℕ} (f : SchwartzNPoint d n)
    (hf : tsupport (f : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n) :
    VanishesToInfiniteOrderOnCoincidence (f.osConj) := by
  have hosConj :
      tsupport ((f.osConj : SchwartzNPoint d n) : NPointDomain d n → ℂ) ⊆
        OrderedNegativeTimeRegion d n := by
    intro x hx i
    have hxpre_conj :
        x ∈ tsupport (fun y : NPointDomain d n =>
          starRingEnd ℂ (f (timeReflectionN d y))) := by
      change x ∈ tsupport (fun y : NPointDomain d n =>
        starRingEnd ℂ (f (timeReflectionN d y))) at hx
      exact hx
    have hxpre :
        timeReflectionN d x ∈ tsupport (f : NPointDomain d n → ℂ) := by
      exact tsupport_comp_subset_preimage (f : NPointDomain d n → ℂ)
        (f := timeReflectionN d)
        (timeReflectionNHomeomorph_local (d := d) (n := n)).continuous_toFun
        ((tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _)
          (fun y : NPointDomain d n => f (timeReflectionN d y))) hxpre_conj)
    have hpos := hf hxpre
    constructor
    · have : 0 < timeReflectionN d x i 0 := (hpos i).1
      simpa [timeReflectionN, timeReflection] using this
    · intro j hij
      have : timeReflectionN d x i 0 < timeReflectionN d x j 0 := (hpos i).2 j hij
      simpa [timeReflectionN, timeReflection] using this
  have hdisj :
      Disjoint
        (tsupport ((f.osConj : SchwartzNPoint d n) : NPointDomain d n → ℂ))
        (CoincidenceLocus d n) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxsupport hxcoin
    exact
      (not_mem_CoincidenceLocus_of_mem_OrderedNegativeTimeRegion
        (hosConj hxsupport)) hxcoin
  exact VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint (f := f.osConj) hdisj

/-- Time reflection of configurations is an involution. -/
theorem timeReflectionN_timeReflectionN_local {n : ℕ} (x : NPointDomain d n) :
    timeReflectionN d (timeReflectionN d x) = x :=
  funext fun i => timeReflection_timeReflection d (x i)

/-- The OS conjugate read through time reflection is the complex conjugate. -/
theorem osConj_comp_timeReflectionN_local {n : ℕ} (f : SchwartzNPoint d n) :
    (fun x => f.osConj (timeReflectionN d x)) = fun x => starRingEnd ℂ (f x) :=
  funext fun x => by
    rw [SchwartzNPoint.osConj_apply, timeReflectionN_timeReflectionN_local]

/-- The OS conjugate of an ordered positive-time test function, read through time
reflection, is supported in the ordered positive-time region. -/
theorem tsupport_ofClassical_osConj_comp_subset_local {n : ℕ} (f : SchwartzNPoint d n)
    (hf_ord : tsupport (f : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n) :
    tsupport (fun x => (ZeroDiagonalSchwartz.ofClassical f.osConj).1 (timeReflectionN d x)) ⊆
      OrderedPositiveTimeRegion d n := by
  rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _
    (VanishesToInfiniteOrderOnCoincidence_osConj_of_tsupport_subset_orderedPositiveTimeRegion_local
      (d := d) f hf_ord), osConj_comp_timeReflectionN_local]
  exact (tsupport_comp_subset (g := starRingEnd ℂ) (map_zero _) _).trans hf_ord

omit [NeZero d] in
/-- An ordered positive-time test function keeps its support as a zero-diagonal test. -/
theorem tsupport_ofClassical_subset_local {m : ℕ} (g : SchwartzNPoint d m)
    (hg_ord : tsupport (g : NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m) :
    tsupport ((ZeroDiagonalSchwartz.ofClassical g).1 : NPointDomain d m → ℂ) ⊆
      OrderedPositiveTimeRegion d m := by
  rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _
    (VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion g hg_ord)]
  exact hg_ord

/-- Euclidean cluster property specialized to the exact translated single-split
shell appearing in the BV cluster route. This isolates the genuine OS-I
large-spatial input before any boundary-value comparison is applied. -/
theorem schwinger_cluster_osConjTensorProduct_translate_spatial_right_local
    (OS : OsterwalderSchraderAxioms d)
    (n m : ℕ)
    (f : SchwartzNPoint d n)
    (hf_ord : tsupport ((f : SchwartzNPoint d n) :
        NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n)
    (g : SchwartzNPoint d m)
    (hg_ord : tsupport ((g : SchwartzNPoint d m) :
        NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, R > 0 ∧
      ∀ a : Fin d → ℝ, (∑ i : Fin d, (a i)^2) > R^2 →
        ‖OS.S (n + m) (ZeroDiagonalSchwartz.ofClassical
            (f.osConjTensorProduct
              (translateSchwartzNPoint (d := d) (Fin.cons 0 a) g))) -
          OS.S n (ZeroDiagonalSchwartz.ofClassical (f.osConj)) *
            OS.S m (ZeroDiagonalSchwartz.ofClassical g)‖ < ε := by
  let f0 : ZeroDiagonalSchwartz d n := ZeroDiagonalSchwartz.ofClassical (f.osConj)
  let g0 : ZeroDiagonalSchwartz d m := ZeroDiagonalSchwartz.ofClassical g
  intro ε hε
  obtain ⟨R, hR, hcluster⟩ := OS.E4_cluster n m f0 g0
    (tsupport_ofClassical_osConj_comp_subset_local f hf_ord)
    (tsupport_ofClassical_subset_local g hg_ord) ε hε
  refine ⟨R, hR, ?_⟩
  intro a ha_large
  let a0 : SpacetimeDim d := Fin.cons 0 a
  have ha0 : a0 0 = 0 := by simp [a0]
  let g_translated : SchwartzNPoint d m := translateSchwartzNPoint (d := d) a0 g
  have hg_translated_ord :
      tsupport ((g_translated : SchwartzNPoint d m) :
        NPointDomain d m → ℂ) ⊆ OrderedPositiveTimeRegion d m :=
    translateSchwartzNPoint_preserves_ordered_positive_tsupport_spatial
      (d := d) a0 ha0 g hg_ord
  have hf0_vanish :
      VanishesToInfiniteOrderOnCoincidence (f.osConj) :=
    VanishesToInfiniteOrderOnCoincidence_osConj_of_tsupport_subset_orderedPositiveTimeRegion_local
      (d := d) f hf_ord
  have hg0_vanish :
      VanishesToInfiniteOrderOnCoincidence g :=
    VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion
      g hg_ord
  have hga_vanish :
      VanishesToInfiniteOrderOnCoincidence g_translated :=
    VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion
      g_translated hg_translated_ord
  let g_a : ZeroDiagonalSchwartz d m := ZeroDiagonalSchwartz.ofClassical g_translated
  have hg_a :
      ∀ x : NPointDomain d m, g_a.1 x = g0.1 (fun i => x i - a0) := by
    intro x
    simp [g_a, g0, g_translated, a0, translateSchwartzNPoint_apply,
      ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes, hg0_vanish, hga_vanish]
  let fg_a : ZeroDiagonalSchwartz d (n + m) := ZeroDiagonalSchwartz.ofClassical
    (f.osConjTensorProduct g_translated)
  have hfg_vanish :
      VanishesToInfiniteOrderOnCoincidence (f.osConjTensorProduct g_translated) :=
    VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
      (d := d) (f := f) (g := g_translated) hf_ord hg_translated_ord
  have hfg_a :
      ∀ x : NPointDomain d (n + m),
        fg_a.1 x = f0.1 (splitFirst n m x) * g_a.1 (splitLast n m x) := by
    intro x
    rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes
      (f := f.osConjTensorProduct g_translated) hfg_vanish]
    rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes
      (f := f.osConj) hf0_vanish]
    rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes
      (f := g_translated) hga_vanish]
    simp [g_translated, translateSchwartzNPoint_apply, SchwartzNPoint.osConjTensorProduct]
  simpa [f0, g0, a0] using hcluster a0 ha0 (by simpa [a0] using ha_large) g_a hg_a fg_a hfg_a
