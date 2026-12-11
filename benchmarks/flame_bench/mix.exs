defmodule FlameBench.MixProject do
  use Mix.Project

  def project do
    [
      app: :flame_bench,
      version: "0.1.0",
      elixir: "~> 1.17",
      start_permanent: false,
      deps: deps()
    ]
  end

  def application do
    [extra_applications: [:logger]]
  end

  defp deps do
    [
      {:flame, "~> 0.5"},
      {:flame_slurm_backend, github: "marcnnn/flame_slurm_backend"},
      {:jason, "~> 1.4"}
    ]
  end
end
