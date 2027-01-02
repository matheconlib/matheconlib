/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.EventBridge
public import MathEconLibExamples.Econometrics.StaggeredDiD.StudyInference

/-!
# Weighted difference-in-differences studies

This import exposes the full weighted study and its event-time specialization.
For a narrower dependency, import a module under
`MathEconLibExamples.Econometrics.StaggeredDiD` directly.

* `Calendar` checks adoption timing. `Panel` decomposes cohort changes.
* `Study` identifies the weighted target with covariate adjustment.
* `Aggregation` combines arbitrary finite scores. `Draw` computes their mean and bias
  for one joint draw, including shared controls.
* `EventBridge` recovers event-time contrasts without sampling assumptions.
* `StudyInference` gives pointwise intervals for repeated independent blocks.
-/
