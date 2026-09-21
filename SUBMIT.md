# Submitting this package to Palomar

The local project contains the required source, pinned dependencies, complete proof entry point, independent statement file, comparator configuration, license, and structured metadata. The project lives at repository root.

## Before publication

Run `./scripts/check.sh`, read `Challenge.lean`, and review `formalization.yaml` and `PROVENANCE.md`. Confirm the public author and maintainer credits. Check `reports/VERIFICATION.md` for what has actually been verified. M.C.B.'s personal review of the definitions and theorem statements is recorded as author verification in the metadata.

There are ten intentional theorem holes in `Challenge.lean`, used only as the statement of record. Do not replace the proved `Solution.lean` with the Challenge or import the Challenge into the solution.

## Publish the fixed snapshot

Create a public GitHub repository and push this local repository to it. For example, using a repository URL you own:

```sh
git remote add origin https://github.com/bbj-lab/Scope-Reach-Formalized.git
git push -u origin main
git rev-parse HEAD
```

The account placeholder is deliberately confined to this publication example; it is not required metadata. Use the **full 40-character SHA of the pushed commit**. Local files that are not committed and pushed will not be reviewed. `.lake` is a disposable local dependency/build cache and is not part of the submission.

If any source or metadata changes, rerun the checks, commit and push the changes, and use the new SHA.

## Submit

Open [the Palomar submission form](https://submit.palomar-registry.org/) and enter:

| Field | Value |
| --- | --- |
| Repository | The public GitHub repository just published |
| Commit | Full pushed 40-character SHA |
| Project path | Leave blank; project is at repository root |
| Comparator configuration | Leave blank for the conventional `comparator.json` |
| Formalization metadata | Leave blank for the conventional `formalization.yaml` |
| Relationship | Responsible author/maintainer, when submitted by Michael; otherwise actual authorization |
| Existing Palomar ID | Leave blank unless intentionally updating a previously registered entry |

Authenticate repository write access as the form requests. Save the returned status-page URL: it is how to return to the submission. Follow the mechanical verification and editorial review there. Registration is a separate final action after review; preparing or submitting a snapshot does not itself register it.

For agent-driven submission, use the official protocol linked from [Palomar's llms.txt](https://palomar-registry.org/llms.txt), not browser automation of the form. This package does not contain authentication credentials.

The authoritative requirements are [How to submit](https://palomar-registry.org/how-to-submit) and [Palomar's mechanical policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md). They may change after the checks recorded here.
