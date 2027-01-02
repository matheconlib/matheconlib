import { readFileSync } from "node:fs";

const homepagePath = new URL("./content/homepage.json", import.meta.url);

function homepageText(value, field) {
  if (typeof value !== "string" || !value.trim()) {
    throw new Error(`Expected nonempty text in homepage.json for ${field}.`);
  }
  return value;
}

function loadHomepage() {
  const { description, tagline, summary, updated, contributors } =
    JSON.parse(readFileSync(homepagePath, "utf8"));
  if (!Array.isArray(contributors)) {
    throw new Error("Expected a contributor list in homepage.json.");
  }

  // Pass only the known fields to Eleventy's data cascade.
  return {
    description: homepageText(description, "description"),
    tagline: homepageText(tagline, "tagline"),
    summary: homepageText(summary, "summary"),
    updated: homepageText(updated, "updated"),
    contributors: contributors.map(({ name, affiliation, url, linkLabel }) => {
      const profile = new URL(homepageText(url, "contributor.url"));
      if (profile.protocol !== "https:" || profile.username || profile.password) {
        throw new Error("Contributor profile links must use HTTPS without credentials.");
      }
      return {
        name: homepageText(name, "contributor.name"),
        affiliation: affiliation == null ? null : homepageText(affiliation, "contributor.affiliation"),
        url: profile.href,
        linkLabel: homepageText(linkLabel, "contributor.linkLabel")
      };
    })
  };
}

export default function (eleventyConfig) {
  eleventyConfig.addGlobalData("homepage", loadHomepage);
  eleventyConfig.addWatchTarget("./content/homepage.json");
  eleventyConfig.addPassthroughCopy({ "src/assets": "assets" });
  // Root-level icons: browsers request /favicon.ico and /apple-touch-icon.png without reading the page.
  eleventyConfig.addPassthroughCopy({
    "src/favicon.ico": "favicon.ico",
    "src/apple-touch-icon.png": "apple-touch-icon.png"
  });

  return {
    pathPrefix: process.env.PATH_PREFIX || "/",
    dir: {
      input: "src",
      output: "_site",
      includes: "_includes",
      data: "_data"
    },
    htmlTemplateEngine: "njk",
    markdownTemplateEngine: "njk"
  };
}
